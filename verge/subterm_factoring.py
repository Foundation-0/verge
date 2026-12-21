"""
Closed-subterm factoring of compiled Lean 4 proof libraries (M3 + DI-1).

Works on the interned term table of `audit_lean_library(..., emit_term_table=True)`. A closed subterm
(no loose bound variables) that several proofs repeat becomes one private constant. Costs are the ones
the DI-1 gate uses: the distinct nodes of a declaration's type and value, summed over declarations.

For a subterm with `s` nodes used by `k` proofs, whose type needs `c_def` further nodes, the score is

    (k - 1) * s - k - c_def

The new constant costs `s + c_def`, and each proof loses at most `s` nodes and gains one constant. It
loses fewer when something else in the proof still needs part of the subterm, so the score is an upper
bound on the gain. Each greedy step evaluates candidates from the highest score down, measures the real
gain by rewriting the terms, stops once no remaining score can win, and recomputes everything.

`write_factored_project` prints the result as Lean source. Nothing here is trusted: the caller builds
that source, audits it, compares the reports with the DI-1 gate and replays the kernel.
"""

from __future__ import annotations

import argparse
from bisect import bisect_right
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import shutil
import sys

from verge.exact import require
from verge.lean_axiom_auditor import (
    _find_local_lean_source,
    _project_source_roots,
    audit_lean_library,
    check_di1_axiom_inflation,
    split_lean_module_parts,
)

DEFAULT_MAX_PRINTED_NODES = 20_000

LEAF_TAGS = frozenset("bcsnt")
BINDER_TAGS = frozenset("fpl")


class TermGraph:
    """
    Hash-consed terms. A node is `(tag, payload, children)` with the tags of the Lean term table:
    `b` bound variable, `c` constant, `s` sort, `n`/`t` literals, `a` application, `f` lambda,
    `p` pi, `l` let and `j` projection. Children always have smaller ids than their parents.
    """

    def __init__(self) -> None:
        self.nodes: list[tuple[str, str, tuple[int, ...]]] = []
        self.source: list[str] = []
        self.loose: list[int] = []  # smallest n such that every loose variable index is < n
        self.index: dict[tuple[str, str, tuple[int, ...]], int] = {}
        self._reach: dict[int, frozenset[int]] = {}

    def add(self, tag: str, payload: str, children: tuple[int, ...] = (), source: str = "") -> int:
        key = (tag, payload, children)
        known = self.index.get(key)
        if known is not None:
            return known
        nid = len(self.nodes)
        require(all(0 <= c < nid for c in children), f"Node {key} refers to a later node")
        loose = [self.loose[c] for c in children]
        if tag == "b":
            loose = [int(payload) + 1]
        elif tag in BINDER_TAGS:
            loose[-1] = max(loose[-1] - 1, 0)
        self.index[key] = nid
        self.nodes.append(key)
        self.source.append(source)
        self.loose.append(max(loose, default=0))
        return nid

    def is_closed(self, nid: int) -> bool:
        return self.loose[nid] == 0

    def reach(self, *roots: int) -> set[int]:
        seen = set(roots)
        stack = list(seen)
        while stack:
            for child in self.nodes[stack.pop()][2]:
                if child not in seen:
                    seen.add(child)
                    stack.append(child)
        return seen

    def subterms(self, nid: int) -> frozenset[int]:
        """Cached `reach` of one node. Nodes never change, so the cache stays valid."""
        found = self._reach.get(nid)
        if found is None:
            found = self._reach[nid] = frozenset(self.reach(nid))
        return found

    def replace(
        self, root: int, old: int, new: int, on_copy: Callable[[int, int], None] | None = None
    ) -> int:
        """
        `root` with the closed node `old` replaced by the closed node `new`. Closed terms contain no
        index that a surrounding binder could capture, so no shifting is needed.
        """
        require(self.is_closed(old) and self.is_closed(new), "Only closed subterms can be replaced")
        image = {old: new}
        for nid in sorted(self.subterms(root)):
            if nid in image:
                continue
            tag, payload, children = self.nodes[nid]
            mapped = tuple(image[c] for c in children)
            if mapped == children:
                image[nid] = nid
                continue
            image[nid] = self.add(tag, payload, mapped)
            if on_copy is not None:
                on_copy(nid, image[nid])
        return image[root]


@dataclass
class Declaration:
    name: str
    module: str
    type_root: int
    value_root: int | None
    rewritable: bool = False


@dataclass
class Closed:
    """What the Lean export knows about a closed subterm."""

    type_root: int
    is_proof: bool


@dataclass
class Pick:
    """One new constant, with the numbers that justified it."""

    name: str
    module: str
    const: int
    declaration: Declaration
    is_proof: bool
    level_params: list[str]
    size: int
    uses: int
    type_cost: int
    score: int
    gain: int


@dataclass
class Plan:
    graph: TermGraph
    declarations: list[Declaration]
    base_total: int
    total: int
    picks: list[Pick] = field(default_factory=list)

    @property
    def delta_k(self) -> int:
        return self.base_total - self.total


def closed_subterm_score(uses: int, size: int, type_cost: int) -> int:
    """`(k - 1) * s - k - c_def`, the largest possible gain of factoring out one closed subterm."""
    return (uses - 1) * size - uses - type_cost


def declaration_cost(graph: TermGraph, decl: Declaration) -> int:
    """Distinct nodes of the type and the value, as `cost_nodes` in the audit report."""
    nodes = graph.subterms(decl.type_root)
    if decl.value_root is not None:
        nodes = nodes | graph.subterms(decl.value_root)
    return len(nodes)


def level_params_of(graph: TermGraph, roots: Iterable[int]) -> list[str]:
    """Universe parameters in the given terms, which the export writes as `⟨u⟩`."""
    found: set[str] = set()
    for root in roots:
        for nid in graph.subterms(root):
            if graph.nodes[nid][0] in "cs":
                found.update(re.findall("⟨([^⟩]*)⟩", graph.source[nid]))
    return sorted(found)


def greedy_factor(
    graph: TermGraph,
    declarations: list[Declaration],
    closed: dict[int, Closed],
    max_picks: int | None = None,
) -> Plan:
    """
    Factor closed subterms out of rewritable proofs until no candidate has a positive exact gain.

    New constants live in the module of the proofs that use them, so uses are counted per module.
    Statements are never rewritten. New constants are rewritable, so later picks can shorten them.
    """
    decls = [Declaration(**vars(d)) for d in declarations]
    closed = dict(closed)
    base_total = sum(declaration_cost(graph, d) for d in decls)
    plan = Plan(graph, decls, base_total, base_total)

    def note_copy(old: int, new: int) -> None:
        # Replacing a subterm by its definition keeps the type, up to unfolding that definition.
        if old in closed:
            closed.setdefault(new, closed[old])

    while max_picks is None or len(plan.picks) < max_picks:
        users: dict[tuple[str, int], list[Declaration]] = {}
        for d in decls:
            if d.rewritable and d.value_root is not None:
                for nid in graph.subterms(d.value_root):
                    if nid in closed:
                        users.setdefault((d.module, nid), []).append(d)

        queue = []
        for (module, nid), using in users.items():
            size = len(graph.subterms(nid))
            type_cost = len(graph.subterms(closed[nid].type_root) - graph.subterms(nid))
            score = closed_subterm_score(len(using), size, type_cost)
            if score > 0:
                queue.append((-score, module, nid, size, type_cost))
        queue.sort()

        name = f"VergeFactored.c{len(plan.picks)}"
        best: tuple[Pick, list[tuple[Declaration, int]]] | None = None
        for neg_score, module, nid, size, type_cost in queue:
            if best is not None and -neg_score <= best[0].gain:
                break
            levels = level_params_of(graph, (nid, closed[nid].type_root))
            level_src = ".{" + ", ".join(f"⟨{u}⟩" for u in levels) + "}" if levels else ""
            const = graph.add(
                "c", f"{name} {module} {nid}", source=f"@_root_.{name}{level_src}"
            )
            gain = -(size + type_cost)
            rewrites = []
            for d in users[module, nid]:
                root = graph.replace(d.value_root, nid, const, note_copy)
                after = Declaration(d.name, d.module, d.type_root, root)
                gain += declaration_cost(graph, d) - declaration_cost(graph, after)
                rewrites.append((d, root))
            require(gain <= -neg_score, f"Exact gain {gain} exceeds its bound {-neg_score}")
            if gain > 0 and (best is None or gain > best[0].gain):
                info = closed[nid]
                new = Declaration(name, module, info.type_root, nid, rewritable=True)
                pick = Pick(
                    name, module, const, new, info.is_proof, levels,
                    size, len(rewrites), type_cost, -neg_score, gain,
                )
                best = (pick, rewrites)
        if best is None:
            break

        pick, rewrites = best
        for d, root in rewrites:
            d.value_root = root
        decls.append(pick.declaration)
        plan.picks.append(pick)
        total = sum(declaration_cost(graph, d) for d in decls)
        require(total == plan.total - pick.gain, f"{pick.name}: measured {total}, expected {plan.total - pick.gain}")
        plan.total = total
    return plan


def load_term_table(table: dict) -> tuple[TermGraph, list[int], dict[int, Closed]]:
    """The exported rows as a `TermGraph`, the node of each row, and the typed closed subterms."""
    graph = TermGraph()
    ids: list[int] = []
    for line, children, source in table["rows"]:
        tag = line[0]
        payload = line[2:]
        if children:
            payload = payload.rsplit(" ", len(children))[0] if tag == "j" else ""
        ids.append(graph.add(tag, payload, tuple(ids[c] for c in children), source))
    require(len(graph.nodes) == len(ids), "The exported term table repeats a node")
    closed = {ids[n]: Closed(ids[t], is_proof) for n, t, is_proof in table["closed"]}
    require(all(graph.is_closed(n) for n in closed), "An exported closed subterm has loose variables")
    return graph, ids, closed


def printed_size(graph: TermGraph, root: int) -> int:
    """Nodes of the unshared tree, which is what the source text spells out."""
    size: dict[int, int] = {}
    for nid in sorted(graph.subterms(root)):
        size[nid] = 1 + sum(size[c] for c in graph.nodes[nid][2])
    return size[root]


def term_source(graph: TermGraph, root: int, levels: dict[str, str] | None = None) -> str:
    """
    Fully explicit Lean source of a closed term. Every constant and variable is written with `@`, so
    elaboration has nothing to infer. Lambdas and lets are written `@(...)`: without the `@`, Lean
    introduces the implicit binders of the expected type first and shifts every variable.
    `levels` renames universe parameters.
    """
    require(graph.is_closed(root), "Only closed terms can be printed")

    def leaf(source: str) -> str:
        require(source != "", "The term has a node without a source form")
        return re.sub("⟨([^⟩]*)⟩", lambda m: (levels or {}).get(m[1], m[1]), source)

    out: list[str] = []
    # Explicit stack of text still to write and of `(node, binder depth)` still to print.
    stack: list[str | tuple[int, int]] = [(root, 0)]
    while stack:
        item = stack.pop()
        if isinstance(item, str):
            out.append(item)
            continue
        nid, depth = item
        tag, payload, children = graph.nodes[nid]
        if tag == "b":
            out.append(f"@_x{depth - 1 - int(payload)}")
        elif tag in LEAF_TAGS:
            out.append(leaf(graph.source[nid]))
        elif tag == "a":
            spine = [nid]
            while graph.nodes[spine[-1]][0] == "a":
                fn, arg = graph.nodes[spine.pop()][2]
                spine += [arg, fn]
            parts: list[str | tuple[int, int]] = ["("]
            for part in reversed(spine):
                # `@(...)` cannot be the head of an application, but `(@(...))` can.
                wrap = part == spine[-1] and graph.nodes[part][0] in "fl"
                parts += ["(", (part, depth), ")", " "] if wrap else [(part, depth), " "]
            parts[-1] = ")"
            stack.extend(reversed(parts))
        elif tag in "fp":
            head, sep = ("@(fun", " => ") if tag == "f" else ("(∀", ", ")
            stack.extend(
                reversed([f"{head} (_x{depth} : ", (children[0], depth), ")" + sep, (children[1], depth + 1), ")"])
            )
        elif tag == "l":
            stack.extend(
                reversed(
                    [f"@(let _x{depth} : ", (children[0], depth), " := ", (children[1], depth), "; ",
                     (children[2], depth + 1), ")"]
                )
            )
        else:
            require(False, f"No source form for a node with tag {tag}")
    return "".join(out)


def _has_source(graph: TermGraph, root: int) -> bool:
    # A raw projection has no syntax of its own: `x.1` elaborates to a projection function.
    return all(
        graph.nodes[n][0] in "bafpl" or (graph.nodes[n][0] in LEAF_TAGS and graph.source[n] != "")
        for n in graph.subterms(root)
    )


# --- Lean source -------------------------------------------------------------------------------

_HEADER_RE = re.compile(r"\b(?:theorem|lemma)\s+(?P<name>(?:«[^»]*»|[^\s:({\[⦃.]|\.(?!\{))+)")
_UNIVERSE_RE = re.compile(r"^[ \t]*universe[ \t]+(.+)$", re.MULTILINE)


def _blank_comments(text: str) -> str:
    """`text` with comments replaced by spaces, so that offsets stay the same."""
    out = []
    i = 0
    while i < len(text):
        two = text[i : i + 2]
        if two == "--":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
        elif two == "/-":
            depth, end = 1, i + 2
            while depth and end < len(text):
                step = text[end : end + 2]
                depth += {"/-": 1, "-/": -1}.get(step, 0)
                end += 2 if step in ("/-", "-/") else 1
        elif text[i] == '"':
            end = i + 1
            while end < len(text) and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            out.append(text[i : end + 1])
            i = end + 1
            continue
        else:
            out.append(text[i])
            i += 1
            continue
        out.append("".join(c if c == "\n" else " " for c in text[i:end]))
        i = end
    return "".join(out)


@dataclass
class _Site:
    """Where a rewritable theorem sits in its source file, and how to write it back."""

    start: int
    end: int
    prefix: str
    statement: str


def _source_offset(line_starts: list[int], line: int, column: int) -> int:
    return line_starts[line - 1] + column


def _find_sites(table: dict, sources: dict[str, str]) -> dict[str, _Site]:
    """
    Theorems whose source can be replaced by an explicit term without touching anything else.

    A theorem is left alone if its elaboration also creates other constants (matchers and similar),
    since those would disappear, if several declarations come from the same source range, or if its
    header is not a plain `theorem name`.
    """
    decls = table["declarations"]
    ranges: dict[tuple, int] = {}
    for d in decls:
        if d["range"] is not None:
            key = (d["module"], *d["range"])
            ranges[key] = ranges.get(key, 0) + 1
    keys = sorted(d["key"] for d in decls)

    sites: dict[str, _Site] = {}
    for d in decls:
        if not d["is_user_theorem"] or d["module"] not in sources:
            continue
        if ranges[(d["module"], *d["range"])] != 1:
            continue
        after = bisect_right(keys, d["key"])
        # `.` and `#` start a name component in a key, and no other character of a key sorts between.
        if any(k.startswith((d["key"] + ".", d["key"] + "#")) for k in keys[after:]):
            continue
        text = sources[d["module"]]
        line_starts = [0] + [i + 1 for i, c in enumerate(text) if c == "\n"]
        l0, c0, l1, c1 = d["range"]
        start, end = _source_offset(line_starts, l0, c0), _source_offset(line_starts, l1, c1)
        header = _HEADER_RE.search(_blank_comments(text[start:end]))
        if header is None or "_ " in d["statement_src"] or d["statement_src"].endswith("_"):
            continue
        declared = {u for m in _UNIVERSE_RE.finditer(_blank_comments(text[:start])) for u in m[1].split()}
        params = d["level_params"]
        if params and not declared.isdisjoint(params) and not declared.issuperset(params):
            continue
        binder = "" if not params or declared.issuperset(params) else ".{" + ", ".join(params) + "}"
        sites[d["key"]] = _Site(
            start,
            end,
            text[start : start + header.end()] + binder,
            re.sub("⟨([^⟩]*)⟩", r"\1", d["statement_src"]),
        )
    return sites


def plan_factoring(
    report: dict, project_dir: Path, max_printed_nodes: int = DEFAULT_MAX_PRINTED_NODES
) -> tuple[Plan, dict[str, _Site], dict[str, Path]]:
    """Greedy factoring of every theorem of `report` whose source can be written back."""
    require(report.get("term_table") is not None, "The report has no term table; use emit_term_table=True")
    table = report["term_table"]
    graph, ids, closed = load_term_table(table)
    project = Path(project_dir).resolve()
    roots = _project_source_roots(project)
    paths = {
        m: path
        for m in sorted({d["module"] for d in table["declarations"]})
        if (path := _find_local_lean_source(split_lean_module_parts(m), roots)) is not None
    }
    sites = _find_sites(table, {m: p.read_text(encoding="utf-8") for m, p in paths.items()})

    costs = {d["key"]: d["cost_nodes"] for d in report["declarations"]}
    declarations = []
    for d in table["declarations"]:
        value = None if d["value_root"] is None else ids[d["value_root"]]
        decl = Declaration(d["key"], d["module"], ids[d["type_root"]], value)
        measured = declaration_cost(graph, decl)
        require(measured == costs[d["key"]], f"{d['name']}: {measured} nodes, Lean counted {costs[d['key']]}")
        decl.rewritable = (
            d["key"] in sites
            and _has_source(graph, value)
            and printed_size(graph, value) <= max_printed_nodes
        )
        declarations.append(decl)
    usable = {
        n: c for n, c in closed.items() if _has_source(graph, n) and _has_source(graph, c.type_root)
    }
    return greedy_factor(graph, declarations, usable), sites, paths


def _pick_source(graph: TermGraph, pick: Pick) -> str:
    levels = {u: f"verge_u{i}" for i, u in enumerate(pick.level_params)}
    binder = ".{" + ", ".join(levels.values()) + "}" if levels else ""
    kind = "private theorem" if pick.is_proof else "@[reducible] private noncomputable def"
    decl = pick.declaration
    return (
        f"{kind} _root_.{pick.name}{binder} : {term_source(graph, decl.type_root, levels)} :=\n"
        f"  {term_source(graph, decl.value_root, levels)}"
    )


_OPTIONS = "set_option maxRecDepth 100000 in\nset_option linter.unusedVariables false in\n"


def write_factored_project(
    plan: Plan, sites: dict[str, _Site], paths: dict[str, Path], project_dir: Path, out_dir: Path
) -> None:
    """Copy the project without its build output to `out_dir` and write the factored proofs into it."""
    project = Path(project_dir).resolve()
    out = Path(out_dir).resolve()
    require(not out.exists(), f"Refusing to overwrite {out}")
    shutil.copytree(project, out, ignore=shutil.ignore_patterns(".lake", ".git"))

    graph = plan.graph
    picks = {p.const: p for p in plan.picks}
    # Each new constant goes right before the first proof that needs it, after those it needs.
    edits: dict[str, list[tuple[_Site, str]]] = {}
    placed: set[int] = set()
    rewritten = [d for d in plan.declarations if d.rewritable and d.name in sites]
    for d in sorted(rewritten, key=lambda d: (d.module, sites[d.name].start)):
        needed: list[int] = []
        stack = [(c, False) for c in sorted(graph.subterms(d.value_root) & picks.keys())]
        if not stack:
            continue
        while stack:
            const, expanded = stack.pop()
            if const in placed:
                continue
            if expanded:
                placed.add(const)
                needed.append(const)
                continue
            stack.append((const, True))
            body = graph.subterms(picks[const].declaration.value_root)
            stack.extend((c, False) for c in sorted(body & picks.keys()) if c not in placed)
        site = sites[d.name]
        blocks = [_OPTIONS + _pick_source(graph, picks[c]) for c in needed]
        blocks.append(f"{_OPTIONS}{site.prefix} : {site.statement} :=\n  {term_source(graph, d.value_root)}")
        edits.setdefault(d.module, []).append((site, "\n\n".join(blocks)))
    require(len(placed) == len(plan.picks), "A new constant is not used by any proof")

    for module, changes in edits.items():
        text = paths[module].read_text(encoding="utf-8")
        for site, new in sorted(changes, key=lambda c: -c[0].start):
            text = text[: site.start] + new + text[site.end :]
        (out / paths[module].relative_to(project)).write_text(text, encoding="utf-8")


def factor_library(
    project_dir: Path,
    root_module: str,
    out_dir: Path,
    build_first: bool = True,
    replay_fresh: bool = True,
    timeout_seconds: int = 300,
    max_printed_nodes: int = DEFAULT_MAX_PRINTED_NODES,
) -> dict:
    """
    Factor a library, write it to `out_dir`, build it, and compare it with the original.

    The result is `verified` only if the DI-1 gate admits the rebuilt library, the kernel replay
    passes, and Lean counts exactly as many nodes as the plan predicted.
    """
    base = audit_lean_library(
        project_dir, root_module, build_first=build_first, timeout_seconds=timeout_seconds,
        dag_only=True, inline_beta=False, emit_term_table=True,
    )
    plan, sites, paths = plan_factoring(base, project_dir, max_printed_nodes)
    result = {
        "schema_version": "verge-subterm-factoring-v1",
        "root_module": base["root_module"],
        "base_total_nodes": plan.base_total,
        "planned_total_nodes": plan.total,
        "planned_delta_k": plan.delta_k,
        "user_theorems": base["summary"]["total_user_theorems"],
        "rewritable_theorems": sum(1 for d in plan.declarations if d.rewritable and d.name in sites),
        "picks": [
            {
                "name": p.name,
                "module": p.module,
                "kind": "theorem" if p.is_proof else "def",
                "size": p.size,
                "uses": p.uses,
                "type_cost": p.type_cost,
                "score": p.score,
                "gain": p.gain,
            }
            for p in plan.picks
        ],
    }
    if not plan.picks:
        return {**result, "di1": None, "kernel_replay_verified": None, "verified": False}
    write_factored_project(plan, sites, paths, project_dir, out_dir)
    candidate = audit_lean_library(
        out_dir, root_module, build_first=True, timeout_seconds=timeout_seconds,
        dag_only=True, inline_beta=False, replay_kernel=True, replay_fresh=replay_fresh,
    )
    gate = check_di1_axiom_inflation(base, candidate)
    replayed = candidate["kernel_replay"]["verified"] is True
    return {
        **result,
        "di1": gate,
        "kernel_replay_verified": replayed,
        "verified": gate["admitted"] and replayed and gate["candidate_total_nodes"] == plan.total,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Factor repeated closed subterms out of a Lean 4 library and verify the result."
    )
    parser.add_argument("--project", type=Path, required=True, help="Path to Lake project directory.")
    parser.add_argument("--module", type=str, required=True, help="Root Lean module name.")
    parser.add_argument("--out", type=Path, required=True, help="New directory for the factored project.")
    parser.add_argument("--timeout", type=int, default=300, help="Per-command timeout in seconds.")
    args = parser.parse_args(argv)
    result = factor_library(args.project, args.module, args.out, timeout_seconds=args.timeout)
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0 if result["verified"] else 1


if __name__ == "__main__":
    sys.exit(main())
