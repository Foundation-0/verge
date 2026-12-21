"""
Stage-2 Live Lean 4 Proof-Term, Axiom-Footprint, Unused-Hypothesis & Extended-Frege Auditor (M9 + M3 + DI-1).

Runs a real Lean 4 metaprogram against any compiled Lake library (.olean environment) via
`LEAN_NUM_THREADS=1 lake env lean` in an isolated temporary directory (zero modifications to
the target repository), with optional cold kernel replay (`lake env leanchecker --fresh`).

Key external-adoption & soundness invariants (zero floats, zero bare asserts):
  1. Versioned Lean 4.x / Mathlib-scale boundary: inspects `env.header.moduleNames` and
     `env.header.moduleData` directly (`O(|target_modules|)` even when importing Mathlib, with
     zero reliance on internal `SMap.map₁`).
  2. Full declaration coverage: audits all eight `ConstantInfo` constructors across target modules
     (theorems, definitions, opaques, axioms, quotients, inductives, constructors, recursors),
     separates user-authored declarations (`findDeclarationRanges?`) from compiler-synthesised
     auxiliaries (such as `*.mk.injEq` or `*.ctorIdx._impl`), flags user `unsafe` declarations,
     and records kernel type signatures for every referenced or declared axiom.
  3. `sorryAx`-aware unused-binder audit (`M9`): walks `Expr.forallE` and `Expr.lam` in lockstep
     across both public and private user theorems, separating verified (`sorryAx`-free) unused
     `Prop` hypotheses and value binders from incomplete `sorryAx`-tainted stubs. A binder that only
     unused binders mention is unused too.
  4. Extended-Frege compression metrics (`M3`): iterative topological DPs for the cost of copying a
     lemma at each use and of one copy per theorem, bounded, universe-instantiated,
     `Expr.beta`-reduced hash-consed proof-DAG inlining inside Lean, and one structural term table
     shared by all theorems. Terms are compared without metadata at any depth and are not reduced.
  5. Hardened `DI-1` gate: requires every baseline theorem to survive with the same statement digest
     and no new axiom, a strictly smaller node count over every declaration in the target modules,
     and an unchanged import environment. It also rejects new user `unsafe` declarations, custom
     axiom signature swaps, empty candidates and failed kernel replays.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

from verge.exact import frac_str, require


class LeanMemoryLimitExceededError(RuntimeError):
    """Raised when the Lean audit subprocess hits the configured `lean -M` allocator ceiling."""

    def __init__(self, message: str, max_memory_mib: int) -> None:
        super().__init__(message)
        self.max_memory_mib = max_memory_mib

JSON_MARKER = "VERGE_M9_AUDIT_JSON:"

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

DEFAULT_MAX_TREE_DAG_NODES = 100_000
DEFAULT_MAX_TREE_NODES = 10**18
DEFAULT_MAX_BETA_INLINE_DAG_NODES = 1_500_000


def split_lean_module_parts(root_module: str) -> list[str]:
    """
    Validates and splits a Lean 4 module identifier into raw components (stripping outer `«...»`
    guillemets after checking balanced quoting). Supports primed names (`Base.M1'`) and guillemet
    identifiers (`Base.«my-mod»`) while rejecting empty segments (`Base.`, `.Base`, `Base..M1`)
    and unquoted leading digits (`Base.1`).
    """
    require(isinstance(root_module, str) and len(root_module) > 0, f"Invalid Lean module identifier: {root_module!r}")
    parts: list[str] = []
    cur: list[str] = []
    in_guillemet = False
    i = 0
    n = len(root_module)
    while i < n:
        ch = root_module[i]
        if in_guillemet:
            require(ch not in ("\n", "\r", "\x00", "«"), f"Invalid guillemet Lean module identifier: {root_module}")
            cur.append(ch)
            if ch == "»":
                in_guillemet = False
        else:
            if ch == "«":
                require(len(cur) == 0, f"Guillemet must start segment in Lean module identifier: {root_module}")
                in_guillemet = True
                cur.append(ch)
            elif ch == ".":
                seg = "".join(cur)
                cur = []
                parts.append(_validate_lean_segment(seg, root_module))
            else:
                cur.append(ch)
        i += 1
    require(not in_guillemet, f"Unclosed guillemet in Lean module identifier: {root_module}")
    parts.append(_validate_lean_segment("".join(cur), root_module))
    return parts


def _validate_lean_segment(seg: str, full_mod: str) -> str:
    require(len(seg) > 0, f"Empty segment in Lean module identifier: {full_mod}")
    if seg.startswith("«"):
        require(seg.endswith("»") and len(seg) > 2, f"Malformed guillemet segment in Lean module identifier: {full_mod}")
        inner = seg[1:-1]
        require("«" not in inner and "»" not in inner, f"Nested guillemet in Lean module identifier: {full_mod}")
        return inner
    first = seg[0]
    require(first.isalpha() or first == "_", f"Invalid segment start in Lean module identifier: {full_mod}")
    for ch in seg[1:]:
        require(
            ch.isalnum() or ch in ("_", "'", "?", "!"),
            f"Invalid character {ch!r} in Lean module identifier: {full_mod}",
        )
    return seg


def _format_lean_import_path(parts: list[str]) -> str:
    formatted: list[str] = []
    for p in parts:
        needs_quote = (not p) or (not (p[0].isalpha() or p[0] == "_")) or any(
            not (ch.isalnum() or ch in ("_", "'", "?", "!")) for ch in p[1:]
        )
        formatted.append(f"«{p}»" if needs_quote else p)
    return ".".join(formatted)


def _strip_lean_comments(text: str) -> str:
    """Strips Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        elif in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _parse_lean_imports(src_file: Path) -> list[list[str]]:
    """Extracts module import targets from a Lean 4 file's header preamble."""
    cleaned = _strip_lean_comments(src_file.read_text(encoding="utf-8"))
    imports: list[list[str]] = []
    for raw_line in cleaned.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line in ("prelude", "module"):
            continue
        tokens = line.split()
        idx = 0
        while idx < len(tokens) and tokens[idx] in ("public", "private", "meta"):
            idx += 1
        if idx < len(tokens) and tokens[idx] == "import":
            idx += 1
            if idx < len(tokens) and tokens[idx] == "all":
                idx += 1
            if idx < len(tokens):
                mod_tok = tokens[idx]
                try:
                    imports.append(split_lean_module_parts(mod_tok))
                except Exception:
                    pass
            continue
        # Lean 4 requires all imports to appear in the file header before declarations.
        break
    return imports


def _project_source_roots(project_path: Path) -> list[Path]:
    return [project_path] + [
        d for d in sorted(project_path.iterdir()) if d.is_dir() and not d.name.startswith(".")
    ]


def _find_local_lean_source(
    mod_parts: list[str], source_roots: list[Path]
) -> Path | None:
    rel_file = Path(*mod_parts).with_suffix(".lean")
    for base in source_roots:
        cand = base / rel_file
        if cand.is_file():
            return cand.resolve()
    return None


def _detect_stale_oleans(
    project_path: Path,
    mod_parts: list[str],
    extra_imported_modules: list[str] | None = None,
) -> tuple[list[str], list[str], list[str]]:
    """
    Traces the transitive local import closure (including sibling modules outside the root
    module's directory prefix) plus submodules under `mod_parts`, and detects:
      1. Any local imported `.lean` source newer than its compiled `.olean` (or missing `.olean`),
      2. Any imported local module whose `.olean` was rebuilt more recently than the root `.olean`.

    Returns `(stale_sources, checked_local_modules, external_imports)`.
    """
    source_roots = _project_source_roots(project_path)
    build_lib = project_path / ".lake" / "build" / "lib"

    # Map canonical module name -> (olean_rel_path, src_path, required_import)
    local_modules: dict[str, tuple[Path, Path, bool]] = {}
    external_imports: set[str] = set()
    queue: list[tuple[list[str], bool]] = [(list(mod_parts), True)]

    if extra_imported_modules:
        for mod_str in extra_imported_modules:
            try:
                queue.append((split_lean_module_parts(mod_str), True))
            except Exception:
                pass

    # Also include submodules under the root module's directory prefix.
    rel_dir = Path(*mod_parts)
    for base in source_roots:
        d_cand = base / rel_dir
        if d_cand.is_dir():
            for sub_lean in sorted(d_cand.rglob("*.lean")):
                rel_sub = (rel_dir / sub_lean.relative_to(d_cand)).with_suffix("")
                queue.append((list(rel_sub.parts), False))

    visited_keys: set[str] = set()
    while queue:
        parts, is_required = queue.pop(0)
        key = ".".join(parts)
        if key in visited_keys:
            if is_required and key in local_modules:
                olean_rel, src_res, _ = local_modules[key]
                local_modules[key] = (olean_rel, src_res, True)
            continue
        visited_keys.add(key)
        src_res = _find_local_lean_source(parts, source_roots)
        if src_res is None:
            if key != ".".join(mod_parts):
                external_imports.add(key)
            continue
        olean_rel = Path(*parts).with_suffix(".olean")
        local_modules[key] = (olean_rel, src_res, is_required)
        for imp_parts in _parse_lean_imports(src_res):
            imp_key = ".".join(imp_parts)
            if imp_key not in visited_keys:
                queue.append((imp_parts, True))
            elif imp_key in local_modules:
                o_r, s_r, _ = local_modules[imp_key]
                local_modules[imp_key] = (o_r, s_r, True)

    checked_local_modules = sorted(local_modules.keys())
    if not build_lib.is_dir() or not local_modules:
        return [], checked_local_modules, sorted(external_imports)

    root_key = ".".join(mod_parts)
    root_olean_rel = Path(*mod_parts).with_suffix(".olean")
    root_oleans = list(build_lib.glob(f"**/{root_olean_rel.as_posix()}"))
    root_olean_ns = max((op.stat().st_mtime_ns for op in root_oleans), default=None)

    stale: list[str] = []
    for mod_key, (olean_rel, src_resolved, is_required) in sorted(local_modules.items()):
        try:
            rel_label = src_resolved.relative_to(project_path).as_posix()
        except ValueError:
            rel_label = src_resolved.as_posix()
        matching_oleans = list(build_lib.glob(f"**/{olean_rel.as_posix()}"))
        if not matching_oleans:
            if is_required or mod_key == root_key:
                stale.append(rel_label)
            continue
        newest_olean_ns = max(op.stat().st_mtime_ns for op in matching_oleans)
        if src_resolved.stat().st_mtime_ns > newest_olean_ns:
            stale.append(rel_label)
        elif (
            is_required
            and mod_key != root_key
            and root_olean_ns is not None
            and newest_olean_ns > root_olean_ns
        ):
            stale.append(f"{rel_label} (rebuilt more recently than {root_key}.olean)")
    return sorted(set(stale)), checked_local_modules, sorted(external_imports)


def _run_lean_subprocess(
    cmd: list[str],
    cwd: Path,
    env: dict[str, str],
    timeout_seconds: int,
    label: str,
) -> tuple[int, str, str, int]:
    """
    Executes a Lean/Lake command in an isolated process group so timeouts terminate all child
    processes cleanly (`SIGKILL` to process group) and raise `RuntimeError` rather than leaking
    workers or surfacing raw `subprocess.TimeoutExpired`.
    """
    t0_ns = time.monotonic_ns()
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    try:
        out, err = proc.communicate(timeout=timeout_seconds)
    except subprocess.TimeoutExpired as exc:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.communicate()
        raise RuntimeError(f"{label} timed out after {timeout_seconds}s: {' '.join(cmd)}") from exc
    elapsed_ns = time.monotonic_ns() - t0_ns
    return proc.returncode, out, err, elapsed_ns


_LEAN_AUDIT_TEMPLATE = r"""import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.DeclarationRange
import Lean.Data.Json
import __IMPORT_PATH__

open Lean Meta Elab Command

namespace VergeM9Audit

private def buildModuleName (parts : List String) : Name :=
  parts.foldl Name.mkStr Name.anonymous

private def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | e => e

/-- Remove metadata at every depth. `stripMData` only removes it at the root, so two equal terms
    with metadata in different places would otherwise be counted as different nodes. -/
private partial def eraseMData (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  match e with
  | .mdata _ b => eraseMData b
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lit _ => pure e
  | _ =>
    if let some r := (← get)[e]? then
      return r
    let r ← match e with
      | .app f a => pure (.app (← eraseMData f) (← eraseMData a))
      | .lam n d b i => pure (.lam n (← eraseMData d) (← eraseMData b) i)
      | .forallE n d b i => pure (.forallE n (← eraseMData d) (← eraseMData b) i)
      | .letE n d v b i => pure (.letE n (← eraseMData d) (← eraseMData v) (← eraseMData b) i)
      | .proj n i b => pure (.proj n i (← eraseMData b))
      | e => pure e
    modify (·.insert e r)
    pure r

private def childExprs : Expr → Array Expr
  | .app f a => #[f, a]
  | .lam _ t b _ => #[t, b]
  | .forallE _ t b _ => #[t, b]
  | .letE _ t v b _ => #[t, v, b]
  | .mdata _ e => #[e]
  | .proj _ _ s => #[s]
  | _ => #[]

private structure ExprStats where
  dagNodes : Nat
  treeNodes : Nat
  localDagEdges : Std.HashMap Name Nat
  localTreeCalls : Std.HashMap Name Nat
  localConstNodes : Std.HashMap Name Nat
  treeCapped : Bool
  treeCapReason : String

private structure DagBuildState where
  nodeIdx : Std.HashMap Expr Nat
  children : Array (Array Nat)
  constThm : Array (Option Name)
  postOrder : Array Nat
  dagEdges : Std.HashMap Name Nat

private partial def buildDag (e0 : Expr) (localThms : Std.HashSet Name) (st : DagBuildState)
    : Nat × DagBuildState :=
  let e := stripMData e0
  match st.nodeIdx[e]? with
  | some idx => (idx, st)
  | none =>
    let idx := st.children.size
    let thmOpt : Option Name :=
      match e with
      | .const nm _ => if localThms.contains nm then some nm else none
      | _ => none
    let st1 : DagBuildState :=
      { st with
        nodeIdx := st.nodeIdx.insert e idx
        children := st.children.push #[]
        constThm := st.constThm.push thmOpt }
    let chExprs := childExprs e
    let (chIds, st2) := chExprs.foldl (init := (#[], st1)) fun (ids, s) c0 =>
      let c := stripMData c0
      let sEdge :=
        match c with
        | .const nm _ =>
          if localThms.contains nm then
            { s with dagEdges := s.dagEdges.insert nm (s.dagEdges.getD nm 0 + 1) }
          else s
        | _ => s
      let (cid, s') := buildDag c localThms sEdge
      (ids.push cid, s')
    let st3 :=
      { st2 with
        children := st2.children.set! idx chIds
        postOrder := st2.postOrder.push idx }
    (idx, st3)

private def analyzeExpr (root : Expr) (localThms : Std.HashSet Name)
    (dagOnly : Bool) (maxTreeDagNodes : Nat) (maxTreeNodes : Nat) : ExprStats :=
  let rootClean := stripMData root
  let initEdges : Std.HashMap Name Nat :=
    match rootClean with
    | .const nm _ =>
      if localThms.contains nm then ({} : Std.HashMap Name Nat).insert nm 1 else {}
    | _ => {}
  let initState : DagBuildState :=
    { nodeIdx := {}
      children := #[]
      constThm := #[]
      postOrder := #[]
      dagEdges := initEdges }
  let (rootId, st) := buildDag rootClean localThms initState
  let n := st.children.size
  let constNodes : Std.HashMap Name Nat := st.constThm.foldl (init := {}) fun m c =>
    match c with
    | some nm => m.insert nm (m.getD nm 0 + 1)
    | none => m
  if dagOnly then
    { dagNodes := n
      treeNodes := n
      localDagEdges := st.dagEdges
      localTreeCalls := st.dagEdges
      localConstNodes := constNodes
      treeCapped := true
      treeCapReason := "dag_only" }
  else if maxTreeDagNodes > 0 && n > maxTreeDagNodes then
    { dagNodes := n
      treeNodes := n
      localDagEdges := st.dagEdges
      localTreeCalls := st.dagEdges
      localConstNodes := constNodes
      treeCapped := true
      treeCapReason := "max_tree_dag_nodes" }
  else
    Id.run do
      let mut mult : Array Nat := Array.replicate n 0
      mult := mult.set! rootId 1
      let mut treeSz : Nat := 0
      let mut treeCalls : Std.HashMap Name Nat := {}
      let mut capped : Bool := false
      for k in [:n] do
        if capped then
          break
        let u := st.postOrder[n - 1 - k]!
        let mu := mult[u]!
        treeSz := treeSz + mu
        if maxTreeNodes > 0 && treeSz > maxTreeNodes then
          capped := true
          break
        match st.constThm[u]! with
        | some nm => treeCalls := treeCalls.insert nm (treeCalls.getD nm 0 + mu)
        | none => pure ()
        for v in st.children[u]! do
          let nextMu := mult[v]! + mu
          if maxTreeNodes > 0 && nextMu > maxTreeNodes then
            capped := true
            break
          mult := mult.set! v nextMu
      if capped then
        pure { dagNodes := n
               treeNodes := n
               localDagEdges := st.dagEdges
               localTreeCalls := st.dagEdges
               localConstNodes := constNodes
               treeCapped := true
               treeCapReason := "max_tree_nodes" }
      else
        pure { dagNodes := n
               treeNodes := treeSz
               localDagEdges := st.dagEdges
               localTreeCalls := treeCalls
               localConstNodes := constNodes
               treeCapped := false
               treeCapReason := "" }

private partial def countDistinctDagNodesBounded (e0 : Expr) (maxNodes : Nat)
    (seen : Std.HashSet Expr) : Std.HashSet Expr × Bool :=
  if maxNodes > 0 && seen.size > maxNodes then
    (seen, true)
  else
    let e := stripMData e0
    if seen.contains e then
      (seen, false)
    else
      let seen1 := seen.insert e
      if maxNodes > 0 && seen1.size > maxNodes then
        (seen1, true)
      else
        (childExprs e).foldl (init := (seen1, false)) fun (acc, capped) c =>
          if capped then (acc, true) else countDistinctDagNodesBounded c maxNodes acc

private structure BetaInlineState where
  memo : Std.HashMap Expr Expr
  capped : Bool

private partial def betaInlineExpr (e0 : Expr)
    (bodies : Std.HashMap Name (List Name × Expr))
    (cappedThms : Std.HashSet Name)
    (maxNodes : Nat)
    (st : BetaInlineState) : Expr × BetaInlineState :=
  if st.capped then
    (e0, st)
  else
    let e := stripMData e0
    match st.memo[e]? with
    | some cached => (cached, st)
    | none =>
      if maxNodes > 0 && st.memo.size > maxNodes then
        (e, { st with capped := true })
      else
        let (res, st') : Expr × BetaInlineState :=
          match e with
          | .app _ _ =>
            let fn := stripMData e.getAppFn
            let args := e.getAppArgs
            let (args', stArgs) := args.foldl (init := (#[], st)) fun (acc, s) a =>
              let (a', s') := betaInlineExpr a bodies cappedThms maxNodes s
              (acc.push a', s')
            if stArgs.capped then
              (e, stArgs)
            else
              match fn with
              | .const nm us =>
                if cappedThms.contains nm then
                  (e, { stArgs with capped := true })
                else
                  match bodies[nm]? with
                  | some (lparams, bval) =>
                    if lparams.length == us.length then
                      let inst := bval.instantiateLevelParams lparams us
                      (inst.beta args', stArgs)
                    else
                      (mkAppN fn args', stArgs)
                  | none => (mkAppN fn args', stArgs)
              | _ =>
                let (fn', stFn) := betaInlineExpr fn bodies cappedThms maxNodes stArgs
                if stFn.capped then
                  (e, stFn)
                else if (stripMData fn').isLambda then
                  ((stripMData fn').beta args', stFn)
                else
                  (mkAppN fn' args', stFn)
          | .const nm us =>
            if cappedThms.contains nm then
              (e, { st with capped := true })
            else
              match bodies[nm]? with
              | some (lparams, bval) =>
                if lparams.length == us.length then
                  (bval.instantiateLevelParams lparams us, st)
                else
                  (e, st)
              | none => (e, st)
          | .lam n t b bi =>
            let (t', st1) := betaInlineExpr t bodies cappedThms maxNodes st
            let (b', st2) := betaInlineExpr b bodies cappedThms maxNodes st1
            (.lam n t' b' bi, st2)
          | .forallE n t b bi =>
            let (t', st1) := betaInlineExpr t bodies cappedThms maxNodes st
            let (b', st2) := betaInlineExpr b bodies cappedThms maxNodes st1
            (.forallE n t' b' bi, st2)
          | .letE n t v b nd =>
            let (t', st1) := betaInlineExpr t bodies cappedThms maxNodes st
            let (v', st2) := betaInlineExpr v bodies cappedThms maxNodes st1
            let (b', st3) := betaInlineExpr b bodies cappedThms maxNodes st2
            (.letE n t' v' b' nd, st3)
          | .proj ty idx s =>
            let (s', st1) := betaInlineExpr s bodies cappedThms maxNodes st
            (.proj ty idx s', st1)
          | .mdata _ inner => betaInlineExpr inner bodies cappedThms maxNodes st
          | _ => (e, st)
        if st'.capped then
          (e, st')
        else
          (res, { st' with memo := st'.memo.insert e res })

private def binderInfoStr : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

private structure BinderAudit where
  totalBinders : Nat
  propHypotheses : Nat
  unusedPropHypotheses : Array (String × String)
  unusedValueBinders : Array (String × String)

/-- One leading binder: name, kind, whether it is a hypothesis, and its domain in the type and in
    the value. Both domains may mention earlier binders only. -/
private structure LeadingBinder where
  name : Name
  info : BinderInfo
  isHyp : Bool
  typeDom : Expr
  valueDom : Expr
  deriving Inhabited

private partial def leadingBinders (ty val : Expr) (fvars : Array Expr) (acc : Array LeadingBinder)
    : MetaM (Array LeadingBinder × Expr × Expr) := do
  match stripMData ty, stripMData val with
  | .forallE n dom body bi, .lam _ valDom valBody _ =>
    let domInst := dom.instantiateRev fvars
    let isP ← try Meta.isProp domInst catch _ => pure false
    Meta.withLocalDecl n bi domInst fun fvar =>
      leadingBinders body valBody (fvars.push fvar) (acc.push ⟨n, bi, isP, dom, valDom⟩)
  | ty, val => pure (acc, ty, val)

/-- A binder is live if the conclusion, the proof body or the domain of a live binder mentions it.
    Domains mention earlier binders only, so one pass from the last binder reaches the fixpoint. -/
private def auditBinders (ty val : Expr) : MetaM BinderAudit := do
  let (binders, concl, body) ← leadingBinders ty val #[] #[]
  let n := binders.size
  let mut live : Array Bool := Array.replicate n false
  for k in [:n] do
    let i := n - 1 - k
    let mut isLive := concl.hasLooseBVar k || body.hasLooseBVar k
    for j in [i + 1:n] do
      if !isLive && live[j]! then
        let b := binders[j]!
        isLive := b.typeDom.hasLooseBVar (j - 1 - i) || b.valueDom.hasLooseBVar (j - 1 - i)
    live := live.set! i isLive
  let dead (hyp : Bool) : Array (String × String) :=
    (Array.range n).filterMap fun i =>
      let b := binders[i]!
      if !live[i]! && b.isHyp == hyp then some (b.name.toString, binderInfoStr b.info) else none
  pure { totalBinders := n
         propHypotheses := (binders.filter (·.isHyp)).size
         unusedPropHypotheses := dead true
         unusedValueBinders := dead false }

private def isTargetModule (rootMod modName : Name) : Bool :=
  modName == rootMod || rootMod.isPrefixOf modName

private def countMapToJson (m : Std.HashMap Name Nat) : Json :=
  let pairs := m.toArray.qsort fun a b => a.1.toString < b.1.toString
  Json.mkObj (pairs.toList.map fun (k, v) => (k.toString, Json.str (toString v)))

private def pairsToJson (arr : Array (String × String)) : Json :=
  Json.arr (arr.map fun (n, bi) => Json.mkObj [("name", Json.str n), ("binder_info", Json.str bi)])

/-- Fresh uncached transitive axiom collector across all eight `ConstantInfo` constructors,
    preventing `ExportedAxiomsState` undercounts on cyclic inductive types. -/
private partial def collectAxiomsFresh (env : Environment) (root : Name) : Array Name :=
  let rec visit (c : Name) (seen : Std.HashSet Name) (axs : Std.HashSet Name)
      : Std.HashSet Name × Std.HashSet Name :=
    if seen.contains c then
      (seen, axs)
    else
      let seen1 := seen.insert c
      let visitExpr (e : Expr) (st : Std.HashSet Name × Std.HashSet Name) :=
        e.getUsedConstants.foldl (fun (s, a) dep => visit dep s a) st
      match env.find? c with
      | some (.axiomInfo v) =>
        visitExpr v.type (seen1, axs.insert c)
      | some (.defnInfo v) =>
        visitExpr v.value (visitExpr v.type (seen1, axs))
      | some (.thmInfo v) =>
        visitExpr v.value (visitExpr v.type (seen1, axs))
      | some (.opaqueInfo v) =>
        visitExpr v.value (visitExpr v.type (seen1, axs))
      | some (.quotInfo _) =>
        (seen1, axs)
      | some (.ctorInfo v) =>
        visitExpr v.type (seen1, axs)
      | some (.recInfo v) =>
        visitExpr v.type (seen1, axs)
      | some (.inductInfo v) =>
        let stType := visitExpr v.type (seen1, axs)
        v.ctors.foldl (fun (s, a) ctor => visit ctor s a) stType
      | none => (seen1, axs)
  let (_, axSet) := visit root {} {}
  axSet.toArray.qsort fun a b => a.toString < b.toString

/-- Injective text form of a name (`Name.toString` can print two different names alike). -/
private def nameKey : Name → String
  | .anonymous => ""
  | .str p s => nameKey p ++ "." ++ s.quote
  | .num p n => nameKey p ++ "#" ++ toString n

private def levelKey : Level → String
  | .zero => "0"
  | .succ l => "S(" ++ levelKey l ++ ")"
  | .max a b => "M(" ++ levelKey a ++ "," ++ levelKey b ++ ")"
  | .imax a b => "I(" ++ levelKey a ++ "," ++ levelKey b ++ ")"
  | .param n => "P(" ++ nameKey n ++ ")"
  | .mvar m => "V(" ++ nameKey m.name ++ ")"

/-- Hash-consed term table. Each line is one node whose children are earlier line numbers, so
    `lines` is a canonical text form up to metadata, binder names and binder kinds. Nothing is
    reduced, and universe levels and de Bruijn indices are part of the line. One table can hold any
    number of terms, which then share all equal nodes. -/
private structure TermTable where
  memo : Std.HashMap Expr Nat := {}
  ids : Std.HashMap String Nat := {}
  lines : Array String := #[]
  children : Array (Array Nat) := #[]
  terms : Array Expr := #[]
  refs : Std.HashSet Name := {}

private partial def addTerm (localConsts : Std.HashSet Name) (e : Expr) (t : TermTable)
    : Nat × TermTable :=
  match e with
  | .mdata _ b => addTerm localConsts b t
  | _ =>
    match t.memo[e]? with
    | some i => (i, t)
    | none =>
      let noteRef (n : Name) (t : TermTable) : TermTable :=
        if localConsts.contains n then { t with refs := t.refs.insert n } else t
      let node (tag : String) (cs : List Expr) (t : TermTable) : String × Array Nat × TermTable :=
        cs.foldl (init := (tag, #[], t)) fun (acc, ids, t) c =>
          let (i, t) := addTerm localConsts c t
          (acc ++ " " ++ toString i, ids.push i, t)
      let (line, children, t) : String × Array Nat × TermTable :=
        match e with
        | .bvar i => ("b " ++ toString i, #[], t)
        | .sort l => ("s " ++ levelKey l, #[], t)
        | .const n ls =>
          ("c " ++ nameKey n ++ " " ++ " ".intercalate (ls.map levelKey), #[], noteRef n t)
        | .app f a => node "a" [f, a] t
        | .lam _ d b _ => node "f" [d, b] t
        | .forallE _ d b _ => node "p" [d, b] t
        | .letE _ d v b _ => node "l" [d, v, b] t
        | .proj n i b => node ("j " ++ nameKey n ++ " " ++ toString i) [b] (noteRef n t)
        | .lit (.natVal n) => ("n " ++ toString n, #[], t)
        | .lit (.strVal v) => ("t " ++ v.quote, #[], t)
        | other => ("? " ++ (toString other).quote, #[], t)
      let (i, t) :=
        match t.ids[line]? with
        | some i => (i, t)
        | none =>
          let i := t.lines.size
          (i, { t with
                ids := t.ids.insert line i
                lines := t.lines.push line
                children := t.children.push children
                terms := t.terms.push e })
      (i, { t with memo := t.memo.insert e i })

private def constantValue? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- Source text of a constant that resolves from any namespace, or `""` if it has none. -/
private def constSrc (n : Name) : String :=
  let n := (privateToUserName? n).getD n
  if n.hasMacroScopes || n.components.any (fun c => !c.isStr) then ""
  else "@_root_." ++ ".".intercalate (n.components.map fun c => "«" ++ c.getString! ++ "»")

/-- Source text of a level. Parameters are written `⟨u⟩` so that they can be renamed. -/
private def levelSrc : Level → String
  | .zero => "0"
  | .succ l => "(" ++ levelSrc l ++ "+1)"
  | .max a b => "(max " ++ levelSrc a ++ " " ++ levelSrc b ++ ")"
  | .imax a b => "(imax " ++ levelSrc a ++ " " ++ levelSrc b ++ ")"
  | .param n => "⟨" ++ n.toString ++ "⟩"
  | .mvar _ => "_"

private def levelsSrc : List Level → String
  | [] => ""
  | ls => ".{" ++ ", ".intercalate (ls.map levelSrc) ++ "}"

/-- Fully explicit source text of a statement that keeps its binder names and binder kinds. -/
private partial def statementSrc (e : Expr) (vars : List String) : String :=
  let bind (n : Name) : String :=
    let s := "«" ++ n.toString (escape := false) ++ "»"
    if n.isAtomic && n.isStr && !n.hasMacroScopes && !vars.contains s then s
    else "_y" ++ toString vars.length
  match e with
  | .mdata _ b => statementSrc b vars
  | .bvar i => "@" ++ vars.getD i "_"
  | .sort l => "(Sort " ++ levelSrc l ++ ")"
  | .const n ls => constSrc n ++ levelsSrc ls
  | .app .. =>
    -- One flat spine: `@` turns off implicit arguments only for the arguments that follow it.
    let e := (eraseMData e).run' {}
    "(" ++ statementSrc e.getAppFn vars
      ++ e.getAppArgs.foldl (fun acc a => acc ++ " " ++ statementSrc a vars) "" ++ ")"
  | .lam n d b bi =>
    let (l, r) := brackets bi
    let v := bind n
    "(fun " ++ l ++ v ++ " : " ++ statementSrc d vars ++ r ++ " => " ++ statementSrc b (v :: vars) ++ ")"
  | .forallE n d b bi =>
    let (l, r) := brackets bi
    let v := bind n
    "(∀ " ++ l ++ v ++ " : " ++ statementSrc d vars ++ r ++ ", " ++ statementSrc b (v :: vars) ++ ")"
  | .letE n d v b _ =>
    let x := bind n
    "(let " ++ x ++ " : " ++ statementSrc d vars ++ " := " ++ statementSrc v vars ++ "; "
      ++ statementSrc b (x :: vars) ++ ")"
  | .lit (.natVal n) => "(nat_lit " ++ toString n ++ ")"
  | .lit (.strVal s) => s.quote
  | _ => "_"
where
  brackets : BinderInfo → String × String
    | .default => ("(", ")")
    | .implicit => ("{", "}")
    | .strictImplicit => ("⦃", "⦄")
    | .instImplicit => ("[", "]")

/-- Statement payload, exact node cost and local references of one constant. A theorem's statement
    is its type. For `def` and `opaque` the value is part of the statement, since other statements
    can unfold it. Cost always charges the type and the value. -/
private def declToJson (localConsts : Std.HashSet Name) (nm : Name) (modStr : String)
    (hasRange : Bool) (axioms : Array Name) (ci : ConstantInfo) : Json :=
  let (kind, extra, extraRefs, value?) : String × String × List Name × Option Expr :=
    match ci with
    | .thmInfo v => ("theorem", "", [], some v.value)
    | .defnInfo v =>
      let safety := match v.safety with | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"
      ("def", safety, [], some v.value)
    | .opaqueInfo v => ("opaque", toString v.isUnsafe, [], some v.value)
    | .axiomInfo v => ("axiom", toString v.isUnsafe, [], none)
    | .quotInfo _ => ("quot", "", [], none)
    | .inductInfo v =>
      ("induct", toString v.numParams ++ " " ++ " ".intercalate (v.ctors.map nameKey), v.ctors, none)
    | .ctorInfo v => ("ctor", toString v.cidx, [v.induct], none)
    | .recInfo _ => ("rec", "", [], none)
  let (typeId, tType) := addTerm localConsts ci.type {}
  let (valueId, tAll) :=
    match value? with
    | some v => let (i, t) := addTerm localConsts v tType; (toString i, t)
    | none => ("", tType)
  let isThm := kind == "theorem"
  let tStmt := if isThm then tType else tAll
  let header := kind ++ " " ++ extra ++ " | " ++ " ".intercalate (ci.levelParams.map nameKey)
    ++ " | " ++ toString typeId ++ " " ++ (if isThm then "" else valueId)
  let refsJson (refs : Std.HashSet Name) : Json :=
    let withExtra := extraRefs.foldl (fun s n => if localConsts.contains n then s.insert n else s) refs
    Json.arr ((withExtra.toArray.map nameKey).qsort (· < ·) |>.map Json.str)
  Json.mkObj [
    ("key", Json.str (nameKey nm)),
    ("name", Json.str nm.toString),
    ("module", Json.str modStr),
    ("kind", Json.str kind),
    ("is_private", Json.bool (isPrivateName nm)),
    ("is_synthesized", Json.bool !hasRange),
    ("axioms", Json.arr (axioms.map fun a => Json.str a.toString)),
    ("cost_nodes", Json.num tAll.lines.size),
    ("statement", Json.str (header ++ "\n" ++ "\n".intercalate tStmt.lines.toList)),
    ("statement_refs", refsJson tStmt.refs),
    ("refs", refsJson tAll.refs)
  ]

def runAudit : CommandElabM Unit := do
  let env ← getEnv
  let rootMod : Name := buildModuleName __MODULE_PARTS__
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let mut targetModIdxs : Array Nat := #[]
  for i in [:modNames.size] do
    if isTargetModule rootMod modNames[i]! then
      targetModIdxs := targetModIdxs.push i

  let mut seenConsts : Std.HashSet Name := {}
  let mut localThms : Std.HashSet Name := {}
  let mut userEntries : Array (Name × String × Bool × TheoremVal) := #[]
  let mut synthEntries : Array (Name × String) := #[]
  let mut nonThmUserEntries : Array (Name × String × String × Bool × Bool) := #[]
  let mut synthUnsafeEntries : Array (Name × String × String) := #[]
  let mut userDeclaredAxioms : Array (Name × String) := #[]
  let mut allDecls : Array (Name × String × Bool) := #[]
  let mut axiomsOf : Std.HashMap Name (Array Name) := {}

  for midx in targetModIdxs do
    if midx < modData.size then
      let modStr := modNames[midx]!.toString
      let cnames := modData[midx]!.constNames
      for nm in cnames do
        if !seenConsts.contains nm then
          let ownerOk :=
            match env.getModuleIdxFor? nm with
            | some oidx => oidx.toNat == midx
            | none => true
          if ownerOk then
            seenConsts := seenConsts.insert nm
            let hasRange := (← Lean.findDeclarationRanges? nm).isSome
            allDecls := allDecls.push (nm, modStr, hasRange)
            axiomsOf := axiomsOf.insert nm (collectAxiomsFresh env nm)
            match env.find? nm with
            | some (.thmInfo tv) =>
              if hasRange then
                let isPriv := isPrivateName nm
                localThms := localThms.insert nm
                userEntries := userEntries.push (nm, modStr, isPriv, tv)
              else
                synthEntries := synthEntries.push (nm, modStr)
            | some (.axiomInfo av) =>
              userDeclaredAxioms := userDeclaredAxioms.push (nm, modStr)
              nonThmUserEntries := nonThmUserEntries.push (nm, modStr, "axiom", av.isUnsafe, false)
            | some (.defnInfo dv) =>
              let isU := dv.safety == .unsafe
              let isP := dv.safety == .partial
              if hasRange then
                nonThmUserEntries := nonThmUserEntries.push (nm, modStr, "def", isU, isP)
              else if isU then
                synthUnsafeEntries := synthUnsafeEntries.push (nm, modStr, "def")
            | some (.opaqueInfo ov) =>
              if hasRange then
                nonThmUserEntries := nonThmUserEntries.push (nm, modStr, "opaque", ov.isUnsafe, false)
              else if ov.isUnsafe then
                synthUnsafeEntries := synthUnsafeEntries.push (nm, modStr, "opaque")
            | some (.inductInfo iv) =>
              if hasRange then
                nonThmUserEntries := nonThmUserEntries.push (nm, modStr, "induct", iv.isUnsafe, false)
            | some (.quotInfo _) =>
              if hasRange then
                nonThmUserEntries := nonThmUserEntries.push (nm, modStr, "quot", false, false)
            | _ => pure ()

  let sortedEntries := (userEntries.qsort fun a b => a.1.toString < b.1.toString).map
    fun (nm, modStr, isPriv, tv) => (nm, modStr, isPriv, { tv with value := (eraseMData tv.value).run' {} })
  let mut allAxiomsSeen : Std.HashSet Name := {}
  let mut rawThmMap : Std.HashMap Name TheoremVal := {}
  let mut rawEdgesMap : Std.HashMap Name (Array Name) := {}
  for (nm, _, _, tv) in sortedEntries do
    rawThmMap := rawThmMap.insert nm tv

  let mut preRecords : Array (Name × String × Bool × TheoremVal × Array Name × BinderAudit × ExprStats) := #[]
  for (nm, modStr, isPriv, tv) in sortedEntries do
    let axiomsArr := axiomsOf.getD nm #[]
    for ax in axiomsArr do
      allAxiomsSeen := allAxiomsSeen.insert ax
    let bAudit ← liftTermElabM do
      auditBinders tv.type tv.value
    let eStats := analyzeExpr tv.value localThms __DAG_ONLY__ __MAX_TREE_DAG_NODES__ __MAX_TREE_NODES__
    let deps := eStats.localDagEdges.toArray.map (·.1)
    rawEdgesMap := rawEdgesMap.insert nm deps
    preRecords := preRecords.push (nm, modStr, isPriv, tv, axiomsArr, bAudit, eStats)

  -- Optional topological hash-consed beta-inlined DAG measurement
  let doBetaInline : Bool := __INLINE_BETA__
  let maxBetaNodes : Nat := __MAX_BETA_NODES__
  let mut betaDagSizes : Std.HashMap Name Nat := {}
  let mut betaCappedSet : Std.HashSet Name := {}
  if doBetaInline then
    let mut visited : Std.HashSet Name := {}
    let mut topo : Array Name := #[]
    for (nm, _, _, _, _, _, _) in preRecords do
      if !visited.contains nm then
        let mut stack : Array (Name × Bool) := #[(nm, false)]
        while !stack.isEmpty do
          let (cur, expanded) := stack.back!
          stack := stack.pop
          if expanded then
            topo := topo.push cur
          else if !visited.contains cur then
            visited := visited.insert cur
            stack := stack.push (cur, true)
            for dep in rawEdgesMap.getD cur #[] do
              if rawThmMap.contains dep && !visited.contains dep then
                stack := stack.push (dep, false)

    let mut inlinedBodies : Std.HashMap Name (List Name × Expr) := {}
    for nm in topo do
      let depCapped := (rawEdgesMap.getD nm #[]).any fun dep => betaCappedSet.contains dep
      if depCapped then
        betaCappedSet := betaCappedSet.insert nm
      else
        match rawThmMap[nm]? with
        | some tv =>
          let (inlExpr, stB) :=
            betaInlineExpr tv.value inlinedBodies betaCappedSet maxBetaNodes { memo := {}, capped := false }
          if stB.capped then
            betaCappedSet := betaCappedSet.insert nm
          else
            let (seenDag, dagCapped) := countDistinctDagNodesBounded inlExpr maxBetaNodes {}
            if dagCapped || (maxBetaNodes > 0 && seenDag.size > maxBetaNodes) then
              betaCappedSet := betaCappedSet.insert nm
            else
              betaDagSizes := betaDagSizes.insert nm seenDag.size
              inlinedBodies := inlinedBodies.insert nm (tv.levelParams, inlExpr)
        | none => pure ()

  let mut records : Array Json := #[]
  for (nm, modStr, isPriv, _, axiomsArr, bAudit, eStats) in preRecords do
    let betaNodeJson :=
      match betaDagSizes[nm]? with
      | some sz => Json.num sz
      | none => Json.null
    let recJson := Json.mkObj [
      ("name", Json.str nm.toString),
      ("module", Json.str modStr),
      ("is_private", Json.bool isPriv),
      ("axioms", Json.arr (axiomsArr.map fun a => Json.str a.toString)),
      ("total_binders", Json.num bAudit.totalBinders),
      ("prop_hypotheses", Json.num bAudit.propHypotheses),
      ("unused_prop_hypotheses", pairsToJson bAudit.unusedPropHypotheses),
      ("unused_value_binders", pairsToJson bAudit.unusedValueBinders),
      ("expr_dag_nodes", Json.num eStats.dagNodes),
      ("expr_tree_nodes", Json.str (toString eStats.treeNodes)),
      ("beta_inlined_dag_nodes", betaNodeJson),
      ("beta_inlined_capped", Json.bool (betaCappedSet.contains nm || !doBetaInline)),
      ("tree_capped", Json.bool eStats.treeCapped),
      ("tree_cap_reason", Json.str eStats.treeCapReason),
      ("local_dag_edges", countMapToJson eStats.localDagEdges),
      ("local_tree_calls", countMapToJson eStats.localTreeCalls),
      ("local_const_nodes", countMapToJson eStats.localConstNodes)
    ]
    records := records.push recJson

  let sortedNonThm := nonThmUserEntries.qsort fun a b => a.1.toString < b.1.toString
  let mut nonThmRecords : Array Json := #[]
  for (nm, modStr, kindStr, isU, isP) in sortedNonThm do
    let axiomsArr := axiomsOf.getD nm #[]
    for ax in axiomsArr do
      allAxiomsSeen := allAxiomsSeen.insert ax
    nonThmRecords := nonThmRecords.push (Json.mkObj [
      ("name", Json.str nm.toString),
      ("module", Json.str modStr),
      ("kind", Json.str kindStr),
      ("is_private", Json.bool (isPrivateName nm)),
      ("is_unsafe", Json.bool isU),
      ("is_partial", Json.bool isP),
      ("axioms", Json.arr (axiomsArr.map fun a => Json.str a.toString))
    ])

  let sortedSynth := synthEntries.qsort fun a b => a.1.toString < b.1.toString
  let mut synthRecords : Array Json := #[]
  for (nm, modStr) in sortedSynth do
    let axiomsArr := axiomsOf.getD nm #[]
    synthRecords := synthRecords.push (Json.mkObj [
      ("name", Json.str nm.toString),
      ("module", Json.str modStr),
      ("axioms", Json.arr (axiomsArr.map fun a => Json.str a.toString))
    ])

  let mut declRecords : Array Json := #[]
  for (nm, modStr, hasRange) in allDecls.qsort fun a b => a.1.toString < b.1.toString do
    match env.find? nm with
    | some ci =>
      declRecords := declRecords.push
        (declToJson seenConsts nm modStr hasRange (axiomsOf.getD nm #[]) ci)
    | none => throwError "constant {nm} is listed in {modStr} but missing from the environment"

  -- One table for the whole library: first the theorem proofs, then every other type and value.
  let mut table : TermTable := {}
  for (_, _, _, tv) in sortedEntries do
    table := (addTerm seenConsts tv.value table).2
  let proofNodes := table.lines.size
  let mut tableDecls : Array Json := #[]
  for (nm, modStr, hasRange) in allDecls.qsort fun a b => a.1.toString < b.1.toString do
    if let some ci := env.find? nm then
      let (typeId, t) := addTerm seenConsts ci.type table
      table := t
      let mut valueId := Json.null
      if let some v := constantValue? ci then
        let (i, t) := addTerm seenConsts v table
        table := t
        valueId := Json.num i
      if __EMIT_TERM_TABLE__ then
        let range ← match ← Lean.findDeclarationRanges? nm with
          | some r => pure (Json.arr (#[r.range.pos.line, r.range.pos.column, r.range.endPos.line,
              r.range.endPos.column].map fun (k : Nat) => Json.num k))
          | none => pure Json.null
        let isThm := ci matches .thmInfo _
        tableDecls := tableDecls.push (Json.mkObj [
          ("key", Json.str (nameKey nm)),
          ("name", Json.str nm.toString),
          ("module", Json.str modStr),
          ("is_user_theorem", Json.bool (isThm && hasRange)),
          ("type_root", Json.num typeId),
          ("value_root", valueId),
          ("level_params", Json.arr (ci.levelParams.toArray.map fun n => Json.str n.toString)),
          ("range", range),
          ("statement_src", if isThm then Json.str (statementSrc ci.type []) else Json.null)
        ])
  let libraryNodes := table.lines.size
  let mut termTable := Json.null
  if __EMIT_TERM_TABLE__ then
    let mut closed : Array Json := #[]
    for i in [:proofNodes] do
      let e := table.terms[i]!
      if !e.hasLooseBVars && (e.isApp || e.isBinding || e.isLet) then
        let info ← liftTermElabM do
          try
            let ty ← instantiateMVars (← Meta.inferType e)
            if ty.hasMVar || ty.hasFVar then pure none
            else pure (some (ty, ← Meta.isProof e))
          catch _ => pure none
        if let some (ty, isProof) := info then
          let (tyId, t) := addTerm seenConsts ty table
          table := t
          closed := closed.push (Json.arr #[Json.num i, Json.num tyId, Json.bool isProof])
    let mut rows : Array Json := #[]
    for i in [:table.lines.size] do
      let src := match table.terms[i]! with
        | .const n ls => let c := constSrc n; if c == "" then "" else c ++ levelsSrc ls
        | .sort l => "(Sort " ++ levelSrc l ++ ")"
        | .lit (.natVal n) => "(nat_lit " ++ toString n ++ ")"
        | .lit (.strVal v) => v.quote
        | _ => ""
      rows := rows.push (Json.arr #[Json.str table.lines[i]!,
        Json.arr (table.children[i]!.map fun (k : Nat) => Json.num k), Json.str src])
    termTable := Json.mkObj [
      ("rows", Json.arr rows), ("closed", Json.arr closed), ("declarations", Json.arr tableDecls)]

  let sortedSynthUnsafe := synthUnsafeEntries.qsort fun a b => a.1.toString < b.1.toString
  let synthUnsafeJson := sortedSynthUnsafe.map fun (nm, modStr, kindStr) =>
    Json.mkObj [("name", Json.str nm.toString), ("module", Json.str modStr), ("kind", Json.str kindStr)]

  for (axNm, _) in userDeclaredAxioms do
    allAxiomsSeen := allAxiomsSeen.insert axNm
  let sortedAxNames := allAxiomsSeen.toArray.qsort fun a b => a.toString < b.toString
  let mut axSigPairs : List (String × Json) := []
  for axNm in sortedAxNames do
    let sigStr ← match env.find? axNm with
      | some ci =>
        let fmt ← liftTermElabM (Meta.ppExpr ci.type)
        pure (toString (ci.levelParams.map (·.toString)) ++ " : " ++ toString fmt)
      | none => pure "<missing>"
    axSigPairs := axSigPairs ++ [(axNm.toString, Json.str sigStr)]

  let sortedDeclAxs := userDeclaredAxioms.qsort fun a b => a.1.toString < b.1.toString
  let declAxsJson := sortedDeclAxs.map fun (nm, modStr) =>
    Json.mkObj [("name", Json.str nm.toString), ("module", Json.str modStr)]

  let importedModNames := (modNames.map (·.toString)).qsort (· < ·)
  let payload := Json.mkObj [
    ("root_module", Json.str rootMod.toString),
    ("target_modules_count", Json.num targetModIdxs.size),
    ("imported_modules", Json.arr (importedModNames.map Json.str)),
    ("target_modules", Json.arr (targetModIdxs.map fun i => Json.str modNames[i]!.toString)),
    ("declarations", Json.arr declRecords),
    ("library_interned_proof_nodes", Json.num proofNodes),
    ("library_interned_declaration_nodes", Json.num libraryNodes),
    ("term_table", termTable),
    ("theorems", Json.arr records),
    ("non_theorem_declarations", Json.arr nonThmRecords),
    ("declared_user_axioms", Json.arr declAxsJson),
    ("axiom_signatures", Json.mkObj axSigPairs),
    ("compiler_synthesized", Json.arr synthRecords),
    ("compiler_synthesized_unsafe", Json.arr synthUnsafeJson)
  ]
  IO.println ("VERGE_M9_AUDIT_JSON:" ++ payload.compress)

#eval runAudit

end VergeM9Audit
"""


def _classify_axioms(axioms: list[str]) -> str:
    aset = set(axioms)
    if not aset:
        return "pure_empty"
    if "sorryAx" in aset:
        return "sorry_tainted"
    if not aset.issubset(STANDARD_AXIOMS):
        return "custom_axiom"
    if "Classical.choice" in aset:
        return "classical_choice"
    if "Quot.sound" in aset:
        return "quot_sound"
    if aset == {"propext"}:
        return "propext_only"
    return "other_standard"


def _topological_order(names: list[str], by_name: dict[str, dict], edge_key: str) -> list[str]:
    """
    Every theorem after the theorems it uses. An explicit stack replaces recursion, so chains of
    any depth are fine, and a cycle is an error.
    """
    order: list[str] = []
    state: dict[str, int] = {}  # 1 = visiting, 2 = done
    for start in names:
        stack: list[tuple[str, bool]] = [(start, False)]
        while stack:
            cur, expanded = stack.pop()
            if expanded:
                state[cur] = 2
                order.append(cur)
                continue
            if state.get(cur) == 2:
                continue
            require(cur not in state, f"Unexpected cyclic theorem dependency on {cur}")
            state[cur] = 1
            stack.append((cur, True))
            for ref in sorted(by_name[cur][edge_key], reverse=True):
                if ref in by_name and ref != cur and state.get(ref) != 2:
                    require(state.get(ref) != 1, f"Unexpected cyclic theorem dependency on {ref}")
                    stack.append((ref, False))
    return order


def _inlined_sizes(order: list[str], by_name: dict[str, dict], tree: bool) -> dict[str, int]:
    """
    Size of each proof after every use of a library lemma is replaced by its own inlined proof.

    A tree holds one leaf per use, so each use trades 1 node for the lemma. A hash-consed DAG holds
    one node per distinct constant however many edges reach it, so only those nodes are removed.
    (Constants with different universe levels are different nodes.)
    """
    node_key, edge_key = (
        ("expr_tree_nodes", "local_tree_calls") if tree else ("expr_dag_nodes", "local_dag_edges")
    )
    sizes: dict[str, int] = {}
    for name in order:
        t = by_name[name]
        total = int(t[node_key])
        const_nodes = t.get("local_const_nodes", {})
        for ref, count in t[edge_key].items():
            if ref in by_name and ref != name:
                removed = int(count) if tree else int(const_nodes.get(ref, 1))
                total += int(count) * sizes[ref] - removed
        sizes[name] = total
    return sizes


def _shared_closure_sizes(order: list[str], by_name: dict[str, dict]) -> dict[str, int]:
    """
    Proof nodes of each theorem together with every library lemma it needs, each counted once.

    Reachable sets are bit masks over `order`. Splitting the node counts into bit planes turns the
    weighted sum into a few exact popcounts per theorem.
    """
    position = {name: i for i, name in enumerate(order)}
    planes: list[int] = []
    for name, i in position.items():
        weight = int(by_name[name]["expr_dag_nodes"])
        planes.extend([0] * (weight.bit_length() - len(planes)))
        for b in range(weight.bit_length()):
            if weight >> b & 1:
                planes[b] |= 1 << i
    reach: dict[str, int] = {}
    sizes: dict[str, int] = {}
    for name in order:
        mask = 1 << position[name]
        for ref in by_name[name]["local_dag_edges"]:
            if ref in by_name and ref != name:
                mask |= reach[ref]
        reach[name] = mask
        sizes[name] = sum((mask & plane).bit_count() << b for b, plane in enumerate(planes))
    return sizes


def _compute_ef_metrics(theorems: list[dict], library_interned_nodes: int | None = None) -> dict:
    """
    Exact arbitrary-precision integer & Fraction calculation of:
      1. Intra-proof DAG sharing (`sum(tree_nodes) / sum(dag_nodes)`),
      2. Extended-Frege substitution cost with one lemma copy per use
         (`inlined(T) = dag(T) + sum(edges(T,L)*inlined(L) - const_nodes(T,L))`),
      3. Shared-closure cost with one copy of each needed lemma per theorem,
      4. Sharing across theorems (`sum(dag_nodes) / library_interned_nodes`),
      5. Built & `Expr.beta`-reduced hash-consed proof-DAG size (when uncapped).
    """
    by_name = {t["name"]: t for t in theorems}
    names = sorted(by_name.keys())

    order = _topological_order(names, by_name, "local_dag_edges")
    memo_dag = _inlined_sizes(order, by_name, tree=False)
    memo_tree = _inlined_sizes(order, by_name, tree=True)
    memo_closure = _shared_closure_sizes(order, by_name)

    public_names = [nm for nm in names if not by_name[nm]["is_private"]]
    eval_names = public_names if public_names else names

    all_dag_sum = sum(int(by_name[nm]["expr_dag_nodes"]) for nm in names)
    public_dag_sum = sum(int(by_name[nm]["expr_dag_nodes"]) for nm in eval_names)
    public_tree_sum = sum(int(by_name[nm]["expr_tree_nodes"]) for nm in eval_names)
    public_inlined_dag_sum = sum(memo_dag[nm] for nm in eval_names)
    public_inlined_tree_sum = sum(memo_tree[nm] for nm in eval_names)
    public_closure_sum = sum(memo_closure[nm] for nm in eval_names)
    closure_ratio = Fraction(public_closure_sum, all_dag_sum) if all_dag_sum > 0 else Fraction(0)

    if library_interned_nodes is None:
        interning: dict = {}
    else:
        require(
            0 <= library_interned_nodes <= all_dag_sum,
            f"Interned library has {library_interned_nodes} nodes, more than the {all_dag_sum} it replaces",
        )
        interning_ratio = Fraction(all_dag_sum, library_interned_nodes) if library_interned_nodes else Fraction(0)
        interning = {
            "library_interned_proof_nodes": library_interned_nodes,
            "library_interning_ratio_exact": frac_str(interning_ratio),
            "library_interning_ratio_decimal_3dp": _frac_decimal(interning_ratio, 3),
        }

    beta_exact = all(
        (not by_name[nm].get("beta_inlined_capped", True))
        and (by_name[nm].get("beta_inlined_dag_nodes") is not None)
        for nm in eval_names
    )
    if beta_exact and eval_names:
        public_beta_inlined_sum = sum(int(by_name[nm]["beta_inlined_dag_nodes"]) for nm in eval_names)
        beta_ratio = Fraction(public_beta_inlined_sum, all_dag_sum) if all_dag_sum > 0 else Fraction(0)
    else:
        public_beta_inlined_sum = 0
        beta_ratio = Fraction(0)

    reuse_counts: Counter[str] = Counter()
    reused_by_theorems: Counter[str] = Counter()
    for nm in names:
        for ref_name, cnt_str in by_name[nm]["local_dag_edges"].items():
            if ref_name in by_name:
                reuse_counts[ref_name] += int(cnt_str)
                reused_by_theorems[ref_name] += 1

    top_reused = [
        {
            "theorem": lemma,
            "dag_call_sites": count,
            "referencing_theorems": reused_by_theorems[lemma],
            "lemma_dag_nodes": int(by_name[lemma]["expr_dag_nodes"]),
        }
        for lemma, count in sorted(
            reuse_counts.items(), key=lambda kv: (-kv[1], kv[0])
        )[:10]
    ]

    tree_exact = all(not bool(t.get("tree_capped", False)) for t in theorems)
    intra_ratio = (
        Fraction(public_tree_sum, public_dag_sum) if public_dag_sum > 0 else Fraction(0)
    )
    ef_dag_ratio = (
        Fraction(public_inlined_dag_sum, all_dag_sum) if all_dag_sum > 0 else Fraction(0)
    )
    ef_tree_ratio = (
        Fraction(public_inlined_tree_sum, all_dag_sum) if all_dag_sum > 0 else Fraction(0)
    )

    per_theorem_expansion = []
    for nm in eval_names:
        dag_n = int(by_name[nm]["expr_dag_nodes"])
        inl_n = memo_dag[nm]
        beta_n = by_name[nm].get("beta_inlined_dag_nodes")
        per_theorem_expansion.append(
            {
                "name": nm,
                "dag_nodes": dag_n,
                "inlined_dag_nodes": inl_n,
                "shared_closure_dag_nodes": memo_closure[nm],
                "beta_inlined_dag_nodes": int(beta_n) if beta_n is not None else None,
                "expansion_ratio_exact": frac_str(Fraction(inl_n, dag_n)) if dag_n > 0 else "0",
            }
        )
    max_expanded = max(
        per_theorem_expansion,
        key=lambda r: (Fraction(r["inlined_dag_nodes"], max(1, r["dag_nodes"])), r["name"]),
        default=None,
    )

    return {
        "total_library_theorems_all": len(names),
        "total_library_dag_nodes_all": all_dag_sum,
        "public_theorems_count": len(eval_names),
        "public_dag_nodes": public_dag_sum,
        "public_tree_nodes": str(public_tree_sum) if tree_exact else None,
        "public_tree_nodes_lower_bound": str(public_tree_sum),
        "public_inlined_dag_nodes": str(public_inlined_dag_sum),
        "public_inlined_tree_nodes": str(public_inlined_tree_sum) if tree_exact else None,
        "public_inlined_tree_nodes_lower_bound": str(public_inlined_tree_sum),
        "tree_metrics_exact": tree_exact,
        "beta_inlined_metrics_exact": beta_exact and len(eval_names) > 0,
        "public_beta_inlined_dag_nodes": str(public_beta_inlined_sum) if beta_exact else None,
        "ef_beta_inlined_dag_ratio_exact": frac_str(beta_ratio) if beta_exact else None,
        "ef_beta_inlined_dag_ratio_decimal_3dp": _frac_decimal(beta_ratio, 3) if beta_exact else None,
        "intra_dag_sharing_ratio_exact": frac_str(intra_ratio) if tree_exact else None,
        "intra_dag_sharing_ratio_decimal_3dp": _frac_decimal(intra_ratio, 3) if tree_exact else None,
        "intra_dag_sharing_ratio_lower_bound_exact": frac_str(intra_ratio),
        "intra_dag_sharing_ratio_lower_bound_decimal_3dp": _frac_decimal(intra_ratio, 3),
        "ef_lemma_reuse_ratio_exact": frac_str(ef_dag_ratio),
        "ef_lemma_reuse_ratio_decimal_3dp": _frac_decimal(ef_dag_ratio, 3),
        **interning,
        "public_shared_closure_dag_nodes": str(public_closure_sum),
        "ef_shared_closure_ratio_exact": frac_str(closure_ratio),
        "ef_shared_closure_ratio_decimal_3dp": _frac_decimal(closure_ratio, 3),
        "ef_full_tree_vs_library_dag_exact": frac_str(ef_tree_ratio) if tree_exact else None,
        "ef_full_tree_vs_library_dag_decimal_3dp": _frac_decimal(ef_tree_ratio, 3) if tree_exact else None,
        "ef_full_tree_vs_library_dag_lower_bound_exact": frac_str(ef_tree_ratio),
        "ef_full_tree_vs_library_dag_lower_bound_decimal_3dp": _frac_decimal(ef_tree_ratio, 3),
        "max_single_theorem_dag_expansion": max_expanded,
        "top_reused_lemmas": top_reused,
    }


def _frac_decimal(q: Fraction, places: int = 3) -> str:
    """Exact integer-scaled decimal string rounded half-up (zero IEEE-754 floats)."""
    q = Fraction(q)
    neg = q < 0
    q = abs(q)
    scale = 10**places
    scaled = q * scale
    num = scaled.numerator
    den = scaled.denominator
    whole, rem = divmod(num, den)
    if 2 * rem >= den:
        whole += 1
    int_part, frac_part = divmod(whole, scale)
    sign = "-" if neg and (int_part > 0 or frac_part > 0) else ""
    return f"{sign}{int_part}.{frac_part:0{places}d}"


def _sha256_json(value: object) -> str:
    return hashlib.sha256(json.dumps(value, separators=(",", ":")).encode("utf-8")).hexdigest()


def _statement_digests(declarations: list[dict]) -> dict[str, str]:
    """
    Digest of each declaration's statement and of every local declaration it depends on, so editing
    the body of a `def` changes the digest of each theorem stated with it. Inductive types and their
    constructors refer to each other, so digests are computed per strongly connected component
    (iterative Tarjan, which emits components after the ones they depend on).
    """
    by_key = {d["key"]: d for d in declarations}
    require(len(by_key) == len(declarations), "Duplicate declaration keys in the audit payload")
    order: dict[str, int] = {}
    low: dict[str, int] = {}
    digests: dict[str, str] = {}
    component: list[str] = []
    for root in sorted(by_key):
        if root in order:
            continue
        order[root] = low[root] = len(order)
        component.append(root)
        work = [(root, iter(by_key[root]["statement_refs"]))]
        while work:
            cur, refs = work[-1]
            for ref in refs:
                require(ref in by_key, f"{cur} refers to an unlisted local declaration {ref}")
                if ref not in order:
                    order[ref] = low[ref] = len(order)
                    component.append(ref)
                    work.append((ref, iter(by_key[ref]["statement_refs"])))
                    break
                if ref not in digests:
                    low[cur] = min(low[cur], order[ref])
            else:
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[cur])
                if low[cur] == order[cur]:
                    cut = component.index(cur)
                    members = sorted(component[cut:])
                    del component[cut:]
                    outside = {r for m in members for r in by_key[m]["statement_refs"]} - set(members)
                    shared = _sha256_json(
                        [
                            [[m, _sha256_json(by_key[m]["statement"])] for m in members],
                            [[r, digests[r]] for r in sorted(outside)],
                        ]
                    )
                    for m in members:
                        digests[m] = _sha256_json([m, shared])
    return digests


def _local_dependency_digests(
    project_path: Path, mod_parts: list[str], imported_modules: list[str]
) -> dict[str, str]:
    """Source digests of imported project modules that lie outside the audited root prefix."""
    source_roots = _project_source_roots(project_path)
    digests: dict[str, str] = {}
    for mod in imported_modules:
        parts = split_lean_module_parts(mod)
        if parts[: len(mod_parts)] == mod_parts:
            continue
        src = _find_local_lean_source(parts, source_roots)
        if src is not None:
            digests[mod] = hashlib.sha256(src.read_bytes()).hexdigest()
    return digests


def _reachable_from(starts: set[str], by_key: dict[str, dict]) -> set[str]:
    seen = set(starts)
    stack = list(starts)
    while stack:
        for ref in by_key[stack.pop()]["refs"]:
            if ref not in seen:
                seen.add(ref)
                stack.append(ref)
    return seen


def check_di1_axiom_inflation(
    base_report: dict,
    candidate_report: dict,
    allow_empty_candidate: bool = False,
) -> dict:
    """
    Hardened DI-1 (M3 x M9) guard. A candidate is admitted only if all of these hold:
      1. Every public baseline theorem is still a theorem of the same name and statement digest.
         The digest covers the bodies of local definitions the statement uses. A baseline with only
         private theorems is held to those instead.
      2. No declaration gains an axiom. A declaration matched by name and digest may use only the
         axioms it used in the baseline. Any other one (new, private, synthesized or a `def`) may use
         baseline axioms only if a matched declaration depends on it.
      3. `efTotal < baseTotal`, counting type and value nodes of every target-module declaration.
      4. No module is imported that the baseline did not import, and shared project modules outside
         the target have the same source, so that proofs cannot move somewhere uncounted.
      5. Shared axioms keep their type, no user `unsafe` declaration is new, the candidate has
         theorems if the baseline has any (unless `allow_empty_candidate`), and a requested kernel
         replay passed.
    """
    for label, report in (("base", base_report), ("candidate", candidate_report)):
        require(
            "declarations" in report and "import_environment" in report,
            f"The {label} report has no declaration records; regenerate it with audit_lean_library",
        )
    bs = base_report["summary"]
    cs = candidate_report["summary"]
    base_decls = {d["key"]: d for d in base_report["declarations"]}
    cand_decls = {d["key"]: d for d in candidate_report["declarations"]}

    vacuous_candidate = (
        (not allow_empty_candidate)
        and int(bs.get("total_user_theorems", 0)) > 0
        and int(cs.get("total_user_theorems", 0)) == 0
    )

    # 1. Statements
    user_thms = [d for d in base_decls.values() if d["kind"] == "theorem" and not d["is_synthesized"]]
    required = [d for d in user_thms if not d["is_private"]] or user_thms
    if allow_empty_candidate and int(cs.get("total_user_theorems", 0)) == 0:
        required = []
    missing = sorted(d["name"] for d in required if d["key"] not in cand_decls)
    changed = sorted(
        d["name"]
        for d in required
        if d["key"] in cand_decls and cand_decls[d["key"]]["statement_digest"] != d["statement_digest"]
    )

    # 2. Axioms, per declaration
    base_axioms = set(bs.get("all_declarations_axiom_union", bs["axiom_union"]))
    cand_axioms = set(cs.get("all_declarations_axiom_union", cs["axiom_union"]))
    allowed_for_helpers = base_axioms.union(*(d["axioms"] for d in base_decls.values()))
    matched = {
        k
        for k, d in cand_decls.items()
        if k in base_decls and base_decls[k]["statement_digest"] == d["statement_digest"]
    }
    supporting = _reachable_from(matched, cand_decls)
    inflated = cand_axioms - base_axioms
    inflated_decls: list[dict] = []
    for key, d in sorted(cand_decls.items()):
        if key in matched:
            allowed = set(base_decls[key]["axioms"])
        else:
            allowed = allowed_for_helpers if key in supporting else set()
        new_axioms = sorted(set(d["axioms"]) - allowed)
        if new_axioms:
            inflated.update(new_axioms)
            inflated_decls.append({"name": d["name"], "kind": d["kind"], "new_axioms": new_axioms})

    base_sigs = base_report.get("axiom_signatures", {})
    cand_sigs = candidate_report.get("axiom_signatures", {})
    mismatched_sigs = {ax for ax in base_sigs.keys() & cand_sigs.keys() if base_sigs[ax] != cand_sigs[ax]}
    # Equal printed types can still differ when they mention a local `def`; the digests see that.
    mismatched_sigs.update(
        d["name"]
        for key, d in cand_decls.items()
        if d["kind"] == "axiom" and key in base_decls and key not in matched
    )
    sig_mismatches = sorted(mismatched_sigs)

    # 3. Cost
    base_total = sum(int(d["cost_nodes"]) for d in base_decls.values())
    cand_total = sum(int(d["cost_nodes"]) for d in cand_decls.values())

    # 4. Import environment
    base_env = base_report["import_environment"]
    cand_env = candidate_report["import_environment"]
    new_modules = sorted(set(cand_env["external_modules"]) - set(base_env["external_modules"]))
    base_local = base_env["local_dependency_sha256"]
    cand_local = cand_env["local_dependency_sha256"]
    shared_modules = set(cand_env["external_modules"]) & set(base_env["external_modules"])
    changed_modules = sorted(m for m in shared_modules if base_local.get(m) != cand_local.get(m))

    base_unsafe = set(bs.get("user_unsafe_declarations", []))
    cand_unsafe = set(cs.get("user_unsafe_declarations", []))
    new_unsafe = sorted(cand_unsafe - base_unsafe)

    cand_replay = candidate_report.get("kernel_replay", {})
    replay_failed = bool(cand_replay.get("requested", False)) and (not bool(cand_replay.get("verified", True)))

    reasons: list[str] = []
    if inflated:
        reasons.append("AXIOM_INFLATION")
    if sig_mismatches:
        reasons.append("AXIOM_SIGNATURE_MISMATCH")
    if new_unsafe:
        reasons.append("UNSAFE_DECLARATION_INTRODUCED")
    if vacuous_candidate:
        reasons.append("VACUOUS_ZERO_THEOREM_CANDIDATE")
    if replay_failed:
        reasons.append("KERNEL_REPLAY_FAILED")
    if missing:
        reasons.append("MISSING_THEOREM")
    if changed:
        reasons.append("STATEMENT_MISMATCH")
    if cand_total >= base_total:
        reasons.append("NO_STRICT_DECREASE")
    if new_modules or changed_modules:
        reasons.append("IMPORT_ENVIRONMENT_CHANGED")

    admitted = len(reasons) == 0
    if admitted:
        verdict = "ADMITTED"
    elif inflated and len(reasons) == 1:
        verdict = "AXIOM_INFLATION_DETECTED_REJECTED"
    else:
        verdict = "REJECTED:" + "+".join(reasons)

    return {
        "base_module": base_report["root_module"],
        "candidate_module": candidate_report["root_module"],
        "base_axiom_union": sorted(base_axioms),
        "candidate_axiom_union": sorted(cand_axioms),
        "inflated_axioms": sorted(inflated),
        "inflated_declarations": inflated_decls,
        "axiom_signature_mismatches": sig_mismatches,
        "new_user_unsafe_declarations": new_unsafe,
        "vacuous_candidate_rejected": vacuous_candidate,
        "kernel_replay_failed": replay_failed,
        "missing_theorems": missing,
        "statement_mismatches": changed,
        "base_total_nodes": base_total,
        "candidate_total_nodes": cand_total,
        "delta_k": base_total - cand_total,
        "new_external_modules": new_modules,
        "changed_local_dependencies": changed_modules,
        "rejection_reasons": reasons,
        "admitted": admitted,
        "verdict": verdict,
    }


def audit_lean_library(
    project_dir: Path,
    root_module: str,
    build_first: bool = False,
    timeout_seconds: int = 300,
    dag_only: bool = False,
    max_tree_dag_nodes: int = DEFAULT_MAX_TREE_DAG_NODES,
    max_tree_nodes: int = DEFAULT_MAX_TREE_NODES,
    max_memory_mib: int | None = None,
    replay_kernel: bool = False,
    replay_fresh: bool = False,
    allow_stale_olean: bool = False,
    inline_beta: bool = True,
    max_beta_inline_dag_nodes: int = DEFAULT_MAX_BETA_INLINE_DAG_NODES,
    emit_term_table: bool = False,
) -> dict:
    """
    Audits a compiled Lean 4 Lake library sequentially (`LEAN_NUM_THREADS=1`).
    Does not write any files into `project_dir`. With `emit_term_table`, the report also holds the
    interned term table that `verge.subterm_factoring` works on.
    """
    project_path = Path(project_dir).resolve()
    require(project_path.is_dir(), f"Lean project directory does not exist: {project_path}")
    mod_parts = split_lean_module_parts(root_module)
    canonical_import = _format_lean_import_path(mod_parts)
    require(
        isinstance(timeout_seconds, int) and not isinstance(timeout_seconds, bool) and timeout_seconds > 0,
        f"timeout_seconds must be a positive int, got {timeout_seconds!r}",
    )
    require(isinstance(dag_only, bool), f"dag_only must be bool, got {type(dag_only).__name__}")
    require(isinstance(replay_kernel, bool), f"replay_kernel must be bool, got {type(replay_kernel).__name__}")
    require(isinstance(replay_fresh, bool), f"replay_fresh must be bool, got {type(replay_fresh).__name__}")
    require(
        isinstance(emit_term_table, bool), f"emit_term_table must be bool, got {type(emit_term_table).__name__}"
    )
    require(isinstance(inline_beta, bool), f"inline_beta must be bool, got {type(inline_beta).__name__}")
    require(
        isinstance(max_tree_dag_nodes, int) and not isinstance(max_tree_dag_nodes, bool) and max_tree_dag_nodes >= 0,
        f"max_tree_dag_nodes must be a non-negative int, got {max_tree_dag_nodes!r}",
    )
    require(
        isinstance(max_tree_nodes, int) and not isinstance(max_tree_nodes, bool) and max_tree_nodes >= 0,
        f"max_tree_nodes must be a non-negative int, got {max_tree_nodes!r}",
    )
    require(
        isinstance(max_beta_inline_dag_nodes, int)
        and not isinstance(max_beta_inline_dag_nodes, bool)
        and max_beta_inline_dag_nodes >= 0,
        f"max_beta_inline_dag_nodes must be a non-negative int, got {max_beta_inline_dag_nodes!r}",
    )
    if max_memory_mib is not None:
        require(
            isinstance(max_memory_mib, int) and not isinstance(max_memory_mib, bool) and max_memory_mib > 0,
            f"max_memory_mib must be a positive int or None, got {max_memory_mib!r}",
        )

    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"

    build_elapsed_ns = 0
    checked_local_modules: list[str] = []
    external_imports: list[str] = []
    if build_first:
        rc_b, out_b, err_b, build_elapsed_ns = _run_lean_subprocess(
            ["lake", "build", canonical_import],
            cwd=project_path,
            env=env,
            timeout_seconds=timeout_seconds,
            label=f"lake build {canonical_import}",
        )
        require(
            rc_b == 0,
            f"lake build {canonical_import} failed (rc={rc_b}): {err_b[-800:] or out_b[-800:]}",
        )
        _, checked_local_modules, external_imports = _detect_stale_oleans(project_path, mod_parts)
        stale_sources = []
    else:
        _, checked_local_modules, external_imports = _detect_stale_oleans(project_path, mod_parts)
        stale_sources = []
        if not allow_stale_olean:
            require(
                len(stale_sources) == 0,
                f"Stale or missing compiled .olean detected for modified sources {stale_sources}; "
                f"pass build_first=True (--build) or allow_stale_olean=True.",
            )

    lean_parts_literal = "[" + ", ".join(json.dumps(p) for p in mod_parts) + "]"
    script_src = (
        _LEAN_AUDIT_TEMPLATE.replace("__IMPORT_PATH__", canonical_import)
        .replace("__MODULE_PARTS__", lean_parts_literal)
        .replace("__DAG_ONLY__", "true" if dag_only else "false")
        .replace("__MAX_TREE_DAG_NODES__", str(max_tree_dag_nodes))
        .replace("__MAX_TREE_NODES__", str(max_tree_nodes))
        .replace("__INLINE_BETA__", "true" if inline_beta else "false")
        .replace("__MAX_BETA_NODES__", str(max_beta_inline_dag_nodes))
        .replace("__EMIT_TERM_TABLE__", "true" if emit_term_table else "false")
    )
    with tempfile.TemporaryDirectory(prefix="verge_m9_audit_") as tmp_dir:
        script_path = Path(tmp_dir) / "VergeM9AuditRunner.lean"
        script_path.write_text(script_src, encoding="utf-8")
        lean_cmd = ["lake", "env", "lean"]
        if max_memory_mib is not None:
            lean_cmd.extend(["-M", str(max_memory_mib)])
        lean_cmd.append(str(script_path))
        rc_a, out_a, err_a, audit_elapsed_ns = _run_lean_subprocess(
            lean_cmd,
            cwd=project_path,
            env=env,
            timeout_seconds=timeout_seconds,
            label="Lean M9 audit metaprogram",
        )
        combined_a = out_a + err_a
        if rc_a != 0 and max_memory_mib is not None:
            low_a = combined_a.lower()
            if (
                "excessive memory consumption" in low_a
                or "out of memory" in low_a
                or rc_a in (-9, 137)
            ):
                raise LeanMemoryLimitExceededError(
                    f"Lean M9 audit metaprogram exceeded max_memory_mib={max_memory_mib} "
                    f"(rc={rc_a}): {combined_a[:1500]}",
                    max_memory_mib=max_memory_mib,
                )
        require(
            rc_a == 0,
            f"Lean M9 audit metaprogram failed (rc={rc_a}): {combined_a[:1500]}",
        )

    kernel_replay_info: dict = {
        "requested": replay_kernel,
        "mode": "fresh" if replay_fresh else ("module" if replay_kernel else "none"),
        "verified": None,
        "returncode": None,
        "elapsed_ns": 0,
        "elapsed_ms_decimal": "0.000",
        "error_excerpt": "",
    }
    if replay_kernel:
        replay_cmd = ["lake", "env", "leanchecker"]
        if replay_fresh:
            replay_cmd.append("--fresh")
        replay_cmd.append(canonical_import)
        rc_k, out_k, err_k, replay_ns = _run_lean_subprocess(
            replay_cmd,
            cwd=project_path,
            env=env,
            timeout_seconds=timeout_seconds,
            label=" ".join(replay_cmd),
        )
        kernel_replay_info = {
            "requested": True,
            "mode": "fresh" if replay_fresh else "module",
            "verified": rc_k == 0,
            "returncode": rc_k,
            "elapsed_ns": replay_ns,
            "elapsed_ms_decimal": _frac_decimal(Fraction(replay_ns, 1_000_000), 3),
            "error_excerpt": "" if rc_k == 0 else (err_k + out_k)[-800:].strip(),
        }

    raw_json = None
    for line in out_a.splitlines():
        if line.startswith(JSON_MARKER):
            raw_json = line[len(JSON_MARKER) :]
            break
    require(raw_json is not None, "Audit metaprogram did not emit VERGE_M9_AUDIT_JSON marker")
    parsed = json.loads(raw_json)

    # Re-verify freshness against the kernel-loaded env.header.moduleNames closure so any
    # local sibling dependency imported transitively (even outside the root prefix) is checked.
    kernel_imported_modules = list(parsed.get("imported_modules", []))
    post_stale, checked_local_modules, external_imports = _detect_stale_oleans(
        project_path,
        mod_parts,
        extra_imported_modules=kernel_imported_modules,
    )
    if not build_first:
        stale_sources = sorted(set(stale_sources) | set(post_stale))
        if not allow_stale_olean:
            require(
                len(stale_sources) == 0,
                f"Stale or missing compiled .olean detected across imported module closure {stale_sources}; "
                f"pass build_first=True (--build) or allow_stale_olean=True.",
            )

    digests = _statement_digests(parsed["declarations"])
    declarations = [
        {
            "key": d["key"],
            "name": d["name"],
            "module": d["module"],
            "kind": d["kind"],
            "is_private": d["is_private"],
            "is_synthesized": d["is_synthesized"],
            "axioms": d["axioms"],
            "cost_nodes": int(d["cost_nodes"]),
            "statement_digest": digests[d["key"]],
            "refs": d["refs"],
        }
        for d in parsed["declarations"]
    ]
    external_modules = sorted(set(kernel_imported_modules) - set(parsed["target_modules"]))
    import_environment = {
        "external_modules": external_modules,
        "local_dependency_sha256": _local_dependency_digests(project_path, mod_parts, external_modules),
    }

    all_theorems = parsed["theorems"]
    non_thm_decls = parsed.get("non_theorem_declarations", [])
    declared_user_axioms = parsed.get("declared_user_axioms", [])
    axiom_signatures = parsed.get("axiom_signatures", {})
    compiler_synthesized = parsed.get("compiler_synthesized", [])
    compiler_synthesized_unsafe = parsed.get("compiler_synthesized_unsafe", [])

    public_theorems = [t for t in all_theorems if not t["is_private"]]
    private_theorems = [t for t in all_theorems if t["is_private"]]

    axiom_classes: Counter[str] = Counter()
    axiom_union: set[str] = set()
    private_axiom_union: set[str] = set()
    non_thm_axiom_union: set[str] = set()
    user_unsafe_decls: list[str] = []

    for d in non_thm_decls:
        non_thm_axiom_union.update(d["axioms"])
        if d.get("is_unsafe", False):
            user_unsafe_decls.append(d["name"])
    for ua in declared_user_axioms:
        non_thm_axiom_union.add(ua["name"])

    private_unused_prop_theorems: list[dict] = []
    private_unused_value_theorems: list[dict] = []
    private_unused_prop_count = 0
    private_unused_val_count = 0
    sorry_unused_prop_theorems: list[dict] = []
    sorry_unused_prop_count = 0

    for t in private_theorems:
        axs = list(t["axioms"])
        private_axiom_union.update(axs)
        is_sorry = "sorryAx" in axs
        u_props = list(t["unused_prop_hypotheses"])
        u_vals = list(t["unused_value_binders"])
        if is_sorry:
            if u_props:
                sorry_unused_prop_count += len(u_props)
                sorry_unused_prop_theorems.append(
                    {"name": t["name"], "is_private": True, "sorry_tainted": True, "unused_prop_hypotheses": u_props}
                )
        else:
            private_unused_prop_count += len(u_props)
            private_unused_val_count += len(u_vals)
            if u_props:
                private_unused_prop_theorems.append({"name": t["name"], "unused_prop_hypotheses": u_props})
            if u_vals:
                private_unused_value_theorems.append({"name": t["name"], "unused_value_binders": u_vals})

    synth_non_empty = [
        {"name": s["name"], "module": s["module"], "axioms": list(s["axioms"])}
        for s in compiler_synthesized
        if s["axioms"]
    ]
    unused_prop_theorems: list[dict] = []
    unused_value_theorems: list[dict] = []
    total_binders = 0
    total_prop_hyps = 0
    total_unused_prop_hyps = 0
    total_unused_val_binders = 0

    enriched_public = []
    tree_capped_theorems: list[dict] = []
    for t in all_theorems:
        if t.get("tree_capped", False):
            tree_capped_theorems.append(
                {
                    "name": t["name"],
                    "dag_nodes": int(t["expr_dag_nodes"]),
                    "reason": str(t.get("tree_cap_reason", "")),
                }
            )
    for t in public_theorems:
        axs = list(t["axioms"])
        cls = _classify_axioms(axs)
        is_sorry = cls == "sorry_tainted"
        axiom_classes[cls] += 1
        axiom_union.update(axs)
        total_binders += int(t["total_binders"])
        total_prop_hyps += int(t["prop_hypotheses"])
        u_props = list(t["unused_prop_hypotheses"])
        u_vals = list(t["unused_value_binders"])
        if is_sorry:
            if u_props:
                sorry_unused_prop_count += len(u_props)
                sorry_unused_prop_theorems.append(
                    {"name": t["name"], "is_private": False, "sorry_tainted": True, "unused_prop_hypotheses": u_props}
                )
        else:
            total_unused_prop_hyps += len(u_props)
            total_unused_val_binders += len(u_vals)
            if u_props:
                unused_prop_theorems.append({"name": t["name"], "unused_prop_hypotheses": u_props})
            if u_vals:
                unused_value_theorems.append({"name": t["name"], "unused_value_binders": u_vals})
        enriched_public.append(
            {
                "name": t["name"],
                "module": t["module"],
                "axioms": axs,
                "axiom_class": cls,
                "sorry_tainted": is_sorry,
                "total_binders": int(t["total_binders"]),
                "prop_hypotheses": int(t["prop_hypotheses"]),
                "unused_prop_hypotheses": [] if is_sorry else u_props,
                "unverified_sorry_unused_prop_hypotheses": u_props if is_sorry else [],
                "unused_value_binders": [] if is_sorry else u_vals,
                "expr_dag_nodes": int(t["expr_dag_nodes"]),
                "expr_tree_nodes": str(t["expr_tree_nodes"]),
                "beta_inlined_dag_nodes": t.get("beta_inlined_dag_nodes"),
                "tree_capped": bool(t.get("tree_capped", False)),
                "tree_cap_reason": str(t.get("tree_cap_reason", "")),
                "local_dag_edge_count": sum(int(v) for v in t["local_dag_edges"].values()),
            }
        )

    ef_metrics = _compute_ef_metrics(all_theorems, int(parsed["library_interned_proof_nodes"]))
    declaration_nodes = sum(d["cost_nodes"] for d in declarations)
    interned_declaration_nodes = int(parsed["library_interned_declaration_nodes"])
    require(
        interned_declaration_nodes <= declaration_nodes,
        f"Interned declarations have {interned_declaration_nodes} nodes, more than {declaration_nodes}",
    )
    ef_metrics["total_declaration_nodes"] = declaration_nodes
    ef_metrics["library_interned_declaration_nodes"] = interned_declaration_nodes
    ef_metrics["tree_metrics_exact"] = len(tree_capped_theorems) == 0
    pure_count = axiom_classes.get("pure_empty", 0)

    all_decl_axioms = axiom_union | private_axiom_union | non_thm_axiom_union
    replay_ok_or_unrequested = (not replay_kernel) or bool(kernel_replay_info["verified"])
    all_theorems_pure = (pure_count == len(public_theorems)) and (len(private_axiom_union) == 0)
    all_decls_pure = (
        all_theorems_pure
        and (len(non_thm_axiom_union) == 0)
        and (len(declared_user_axioms) == 0)
        and (len(user_unsafe_decls) == 0)
        and replay_ok_or_unrequested
    )

    return {
        "schema_version": "verge-stage2-lean-m9-audit-v3",
        "root_module": parsed["root_module"],
        "target_modules_count": int(parsed["target_modules_count"]),
        "timings": {
            "build_elapsed_ns": build_elapsed_ns,
            "audit_elapsed_ns": audit_elapsed_ns,
            "audit_elapsed_ms_decimal": _frac_decimal(Fraction(audit_elapsed_ns, 1_000_000), 3),
            "kernel_replay_elapsed_ns": int(kernel_replay_info["elapsed_ns"]),
            "kernel_replay_elapsed_ms_decimal": kernel_replay_info["elapsed_ms_decimal"],
        },
        "stale_olean_sources": stale_sources,
        "source_freshness": {
            "build_first": build_first,
            "allow_stale_olean": allow_stale_olean,
            "freshness_scope": (
                "checked_build"
                if build_first
                else (
                    "unchecked_stale_allowed"
                    if allow_stale_olean
                    else "partial_local_import_closure_mtime"
                )
            ),
            "current_source_verified": build_first and len(stale_sources) == 0,
            "checked_local_modules": checked_local_modules,
            "external_imported_modules_count": len(external_imports),
            "stale_olean_sources": stale_sources,
        },
        "kernel_replay": kernel_replay_info,
        "axiom_signatures": axiom_signatures,
        "audit_limits": {
            "dag_only": dag_only,
            "inline_beta": inline_beta,
            "max_beta_inline_dag_nodes": max_beta_inline_dag_nodes,
            "max_tree_dag_nodes": max_tree_dag_nodes,
            "max_tree_nodes": str(max_tree_nodes),
            "max_memory_mib": max_memory_mib,
            "tree_capped_theorems_count": len(tree_capped_theorems),
            "tree_capped_theorems": tree_capped_theorems,
        },
        "summary": {
            "public_theorems": len(public_theorems),
            "private_theorems": len(private_theorems),
            "total_user_theorems": len(all_theorems),
            "non_theorem_user_declarations": len(non_thm_decls),
            "declared_user_axioms_count": len(declared_user_axioms),
            "declared_user_axioms": declared_user_axioms,
            "user_unsafe_declarations": sorted(user_unsafe_decls),
            "pure_empty_axiom_theorems": pure_count,
            "all_public_pure_empty": (
                pure_count == len(public_theorems)
                and len(declared_user_axioms) == 0
                and len(user_unsafe_decls) == 0
                and replay_ok_or_unrequested
            ),
            "all_user_pure_empty": all_decls_pure,
            "all_theorems_only_pure_empty": all_theorems_pure,
            "all_declarations_pure_empty": all_decls_pure,
            "axiom_class_counts": dict(sorted(axiom_classes.items())),
            "axiom_union": sorted(axiom_union),
            "private_axiom_union": sorted(private_axiom_union),
            "non_theorem_axiom_union": sorted(non_thm_axiom_union),
            "all_declarations_axiom_union": sorted(all_decl_axioms),
            "compiler_synthesized_count": len(compiler_synthesized),
            "compiler_synthesized_non_empty_axioms": synth_non_empty,
            "compiler_synthesized_unsafe_count": len(compiler_synthesized_unsafe),
            "total_public_binders": total_binders,
            "total_public_prop_hypotheses": total_prop_hyps,
            "unused_prop_hypotheses_count": total_unused_prop_hyps,
            "unused_value_binders_count": total_unused_val_binders,
            "private_unused_prop_hypotheses_count": private_unused_prop_count,
            "private_unused_value_binders_count": private_unused_val_count,
            "all_user_unused_prop_hypotheses_count": total_unused_prop_hyps + private_unused_prop_count,
            "all_user_unused_value_binders_count": total_unused_val_binders + private_unused_val_count,
            "sorry_tainted_unused_prop_hypotheses_count": sorry_unused_prop_count,
            "sorry_tainted_theorems_with_unused_prop_hypotheses": sorry_unused_prop_theorems,
            "theorems_with_unused_prop_hypotheses": unused_prop_theorems,
            "theorems_with_unused_value_binders": unused_value_theorems,
            "private_theorems_with_unused_prop_hypotheses": private_unused_prop_theorems,
            "private_theorems_with_unused_value_binders": private_unused_value_theorems,
        },
        "ef_compression": ef_metrics,
        "public_theorems": enriched_public,
        "non_theorem_declarations": non_thm_decls,
        "declarations": declarations,
        "import_environment": import_environment,
        **({"term_table": parsed["term_table"]} if emit_term_table else {}),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Live M9 Lean 4 axiom, unused-hypothesis, kernel-replay, and proof-DAG auditor."
    )
    parser.add_argument("--project", type=Path, required=True, help="Path to Lake project directory.")
    parser.add_argument("--module", type=str, required=True, help="Root Lean module name (e.g. VergeCore).")
    parser.add_argument("--build", action="store_true", help="Run `LEAN_NUM_THREADS=1 lake build` first.")
    parser.add_argument(
        "--replay-kernel",
        action="store_true",
        help="Replay compiled .olean declarations through `lake env leanchecker`.",
    )
    parser.add_argument(
        "--replay-fresh",
        action="store_true",
        help="Include `--fresh` on `leanchecker` to replay transitive toolchain/upstream dependencies.",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=300,
        help="Per-command timeout in seconds (kills entire child process group on expiry).",
    )
    parser.add_argument("--dag-only", action="store_true", help="Skip tree unrolling; audit DAG metrics only.")
    parser.add_argument(
        "--no-inline-beta",
        action="store_true",
        help="Skip hash-consed Expr.beta proof-DAG inlining pass.",
    )
    parser.add_argument(
        "--allow-stale-olean",
        action="store_true",
        help="Allow auditing when `.lean` source mtime is newer than `.olean` without `--build`.",
    )
    parser.add_argument(
        "--max-tree-dag-nodes",
        type=int,
        default=DEFAULT_MAX_TREE_DAG_NODES,
        help="Cap single-theorem DAG size for tree unrolling (0 = unbounded).",
    )
    parser.add_argument(
        "--max-tree-nodes",
        type=int,
        default=DEFAULT_MAX_TREE_NODES,
        help="Cap single-theorem unrolled tree size / node multiplicity (0 = unbounded).",
    )
    parser.add_argument(
        "--max-memory-mib",
        type=int,
        default=None,
        help=(
            "Optional Lean allocator memory ceiling in MiB (`lean -M`). "
            "Values below the Lean environment import baseline (roughly 800 MiB for VergeCore) "
            "fail before theorem auditing with LeanMemoryLimitExceededError."
        ),
    )
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON report path.")
    args = parser.parse_args(argv)

    report = audit_lean_library(
        args.project,
        args.module,
        build_first=args.build,
        timeout_seconds=args.timeout,
        dag_only=args.dag_only,
        max_tree_dag_nodes=args.max_tree_dag_nodes,
        max_tree_nodes=args.max_tree_nodes,
        max_memory_mib=args.max_memory_mib,
        replay_kernel=args.replay_kernel or args.replay_fresh,
        replay_fresh=args.replay_fresh,
        allow_stale_olean=args.allow_stale_olean,
        inline_beta=not args.no_inline_beta,
    )
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    s = report["summary"]
    ef = report["ef_compression"]
    lim = report["audit_limits"]
    kr = report["kernel_replay"]
    replay_tag = "unrequested" if not kr["requested"] else ("PASS" if kr["verified"] else "FAIL")
    beta_tag = (
        f"{ef['ef_beta_inlined_dag_ratio_decimal_3dp']}x"
        if ef.get("beta_inlined_metrics_exact")
        else "capped"
    )
    intra_str = (
        f"intra_dag={ef['intra_dag_sharing_ratio_decimal_3dp']}x"
        if ef["tree_metrics_exact"]
        else f"intra_dag_lower_bound>={ef['intra_dag_sharing_ratio_lower_bound_decimal_3dp']}x(capped)"
    )
    print(
        f"VERGE_M9_LEAN_AUDIT [{report['root_module']}]: "
        f"public_thms={s['public_theorems']} private_thms={s['private_theorems']} "
        f"pure_empty={s['pure_empty_axiom_theorems']}/{s['public_theorems']} "
        f"all_decl_axioms={s['all_declarations_axiom_union']} "
        f"unused_prop_hyps={s['all_user_unused_prop_hypotheses_count']} "
        f"unused_val_binders={s['all_user_unused_value_binders_count']} "
        f"{intra_str} "
        f"ef_recurrence={ef['ef_lemma_reuse_ratio_decimal_3dp']}x "
        f"ef_shared_closure={ef['ef_shared_closure_ratio_decimal_3dp']}x "
        f"library_interning={ef['library_interning_ratio_decimal_3dp']}x "
        f"ef_beta_dag={beta_tag} "
        f"kernel_replay={replay_tag} "
        f"tree_capped={lim['tree_capped_theorems_count']}"
    )
    return 0 if (not kr["requested"] or kr["verified"]) else 1


if __name__ == "__main__":
    sys.exit(main())
