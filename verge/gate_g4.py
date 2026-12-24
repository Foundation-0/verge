"""
Gate G4: frozen-definition pinning and theorem tightness classification for Lean 4 sources.

This module works on Lean 4 source text alone. It needs no Lean toolchain or Lake build,
and it uses only the Python standard library. It contains no floating-point arithmetic and
no bare asserts.

Three checks share a single lexer. The lexer blanks out `--` line comments, nested
`/- ... -/` block comments, string literals and character literals, so text inside
comments or strings cannot affect any verdict.

1. Frozen-definition pinning (`freeze_definitions`, `verify_frozen_definitions`).
   Each named `def`, `abbrev`, `structure` and `inductive` is reduced to its token
   sequence, with whitespace and comments removed. The SHA-256 digest of that sequence is
   recorded in a manifest. Edits that only change formatting or comments keep the same
   digest. Any change to a token (an operator, a constant, a conjunct, or a body
   replaced by `True`) is reported as `FROZEN_DEF_DRIFT`. A pinned name that no longer
   exists is reported as `FROZEN_DEF_MISSING`.

2. Statement-health classification (`classify_theorem_tightness`).
   Every `theorem` and `lemma` gets exactly one diagnostic class:
     CLEAN_NON_VACUOUS, VACUOUS_FALSE_HYP, TRIVIAL_CONCLUSION, WEAKENED_SPEC,
     MISSING_TIGHTNESS_WITNESS, UNPROVEN_ESCAPE.
   Module-level escapes (`axiom`, `opaque`, `unsafe`, `implemented_by`, `sorry`,
   `admit`) are reported as UNPROVEN_ESCAPE. The classifier never inspects
   imports. A self-contained file with no `import` lines is classified on its content
   alone.

3. Combined gate (`gate_g4_check`), which merges the two checks into a single verdict.

The rules are syntactic and deliberately conservative. They catch the common ways a
statement silently stops saying anything. They do not replace the Lean kernel.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Dict, List, Optional, Sequence, Tuple

SCHEMA_MANIFEST = "verge.gate_g4.frozen_defs.v1"
SCHEMA_REPORT = "verge.gate_g4.report.v1"

CLEAN_NON_VACUOUS = "CLEAN_NON_VACUOUS"
VACUOUS_FALSE_HYP = "VACUOUS_FALSE_HYP"
TRIVIAL_CONCLUSION = "TRIVIAL_CONCLUSION"
WEAKENED_SPEC = "WEAKENED_SPEC"
MISSING_TIGHTNESS_WITNESS = "MISSING_TIGHTNESS_WITNESS"
UNPROVEN_ESCAPE = "UNPROVEN_ESCAPE"
FROZEN_DEF_DRIFT = "FROZEN_DEF_DRIFT"
FROZEN_DEF_MISSING = "FROZEN_DEF_MISSING"

# Highest priority first. A theorem with several findings is labelled by the first match.
CLASS_PRIORITY: Tuple[str, ...] = (
    UNPROVEN_ESCAPE,
    FROZEN_DEF_MISSING,
    FROZEN_DEF_DRIFT,
    VACUOUS_FALSE_HYP,
    WEAKENED_SPEC,
    TRIVIAL_CONCLUSION,
    MISSING_TIGHTNESS_WITNESS,
)

FROZEN_KINDS = frozenset({"def", "abbrev", "structure", "inductive"})
THEOREM_KINDS = frozenset({"theorem", "lemma"})
ESCAPE_TOKENS = frozenset({"sorry", "admit", "axiom", "opaque", "unsafe", "implemented_by"})
WITNESS_SUFFIXES = ("_sharp", "_tight", "_attained", "_witness", "_eq")

_OPEN = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩", "⟦": "⟧"}
_CLOSE = frozenset(_OPEN.values())

_REL_OPS = {
    "=": "=", "≠": "≠", "!=": "≠", "<": "<", ">": ">",
    "≤": "≤", "<=": "≤", "≥": "≥", ">=": "≥", "↔": "↔", "<->": "↔",
}
_BOUND_OPS = frozenset({"<", ">", "≤", "≥"})
_ARROWS = frozenset({"→", "->"})
_FORALLS = frozenset({"∀", "forall", "Π"})
_EXISTS = frozenset({"∃", "exists"})
_NOT = frozenset({"¬", "Not"})
_HYP_MARKERS = frozenset(set(_REL_OPS) | {"∧", "∨", "¬", "/\\", "\\/", "False", "True", "∣"})
_NAT_TYPES = frozenset({"Nat", "ℕ"})

# Longest operators first so maximal munch is a simple ordered scan.
_MULTI_OPS = sorted(
    [
        ":=", "<=", ">=", "!=", "->", "<-", "=>", "<->", "&&", "||", "++", "::", "..", "...",
        "<;>", "<|>", "|>.", "|>", "<|", "^^^", "<<<", ">>>", "/\\", "\\/", "==", "≠",
        "<$>", ">>=", "=<<",
    ],
    key=lambda op: (-len(op), op),
)

_DECL_KEYWORDS = (
    "def|theorem|lemma|abbrev|structure|inductive|class|instance|axiom|opaque|example|"
    "namespace|section|end|open|import|variable|universe|set_option|macro|syntax|"
    "macro_rules|notation|infix|infixl|infixr|prefix|postfix|attribute|mutual"
)
_MODIFIERS = "private|protected|noncomputable|partial|unsafe|nonrec|scoped|local"
_DECL_RE = re.compile(
    r"^[ \t]*(?P<attrs>(?:@\[[^\]]*\][ \t\n]*)*)"
    r"(?P<mods>(?:(?:" + _MODIFIERS + r")[ \t]+)*)"
    r"(?P<kw>" + _DECL_KEYWORDS + r"|#[A-Za-z_]+)(?![\w'!?])",
    re.MULTILINE,
)
_IDENT_RE = re.compile(r"[^\W\d][\w'!?₀-₉ᵢ-ᵪ]*(?:\.[^\W\d][\w'!?₀-₉ᵢ-ᵪ]*|\.\d+)*")
_NUM_RE = re.compile(r"0[xX][0-9a-fA-F_]+|0[bB][01_]+|\d[\d_]*(?:\.\d+)?(?:[eE][+-]?\d+)?")


class GateG4Error(ValueError):
    """Raised for malformed input, such as an unterminated comment or string, or a duplicate pin."""


# ---------------------------------------------------------------------------------------
# Lexing
# ---------------------------------------------------------------------------------------


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?."


def strip_comments_and_strings(text: str) -> str:
    """Blank out comments, string literals and char literals, keeping every newline.

    Each removed character becomes a space, or stays a newline, so line numbers and
    column offsets remain valid. Block comments nest the way Lean 4 nests them.
    String literals become the placeholder `""`, so the token structure stays visible.
    """
    out: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "-" and text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        if ch == "/" and text.startswith("/-", i):
            depth = 0
            j = i
            while j < n:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            if depth != 0:
                raise GateG4Error(f"unterminated block comment starting at offset {i}")
            out.append("".join("\n" if c == "\n" else " " for c in text[i:j]))
            i = j
            continue
        if ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                raise GateG4Error(f"unterminated string literal starting at offset {i}")
            body = text[i + 1 : j]
            out.append('"' + "".join("\n" if c == "\n" else " " for c in body) + '"')
            i = j + 1
            continue
        if ch == "'" and (i == 0 or not _is_ident_char(text[i - 1])):
            m = re.match(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'", text[i:])
            if m:
                out.append("' '")
                i += m.end()
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def tokenize(clean_text: str) -> List[str]:
    """Split comment-free Lean text into tokens. Whitespace is never a token."""
    tokens: List[str] = []
    i = 0
    n = len(clean_text)
    while i < n:
        ch = clean_text[i]
        if ch.isspace():
            i += 1
            continue
        if ch == '"':
            j = clean_text.find('"', i + 1)
            tokens.append('""')
            i = j + 1
            continue
        if ch == "«":
            j = clean_text.find("»", i)
            j = n - 1 if j < 0 else j
            tokens.append(clean_text[i : j + 1])
            i = j + 1
            continue
        m = _IDENT_RE.match(clean_text, i)
        if m and m.end() > i:
            tokens.append(m.group(0))
            i = m.end()
            continue
        m = _NUM_RE.match(clean_text, i)
        if m and m.end() > i:
            tokens.append(m.group(0))
            i = m.end()
            continue
        for op in _MULTI_OPS:
            if clean_text.startswith(op, i):
                tokens.append(op)
                i += len(op)
                break
        else:
            tokens.append(ch)
            i += 1
    return tokens


def sha256_hex(data: str) -> str:
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


# ---------------------------------------------------------------------------------------
# Declaration splitting
# ---------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Declaration:
    kind: str
    name: str
    modifiers: Tuple[str, ...]
    attributes: Tuple[str, ...]
    line: int
    tokens: Tuple[str, ...]


@dataclass
class ParsedModule:
    imports: List[str] = field(default_factory=list)
    declarations: List[Declaration] = field(default_factory=list)
    stray_tokens: List[str] = field(default_factory=list)


def parse_module(lean_text: str) -> ParsedModule:
    """Split Lean source into declarations and attach namespace-qualified names.

    A declaration starts at a line whose first token, after any attributes and modifiers,
    is a declaration or command keyword. It runs up to the next such line.
    """
    clean = strip_comments_and_strings(lean_text)
    matches = list(_DECL_RE.finditer(clean))
    module = ParsedModule()
    if matches:
        module.stray_tokens = tokenize(clean[: matches[0].start()])
    else:
        module.stray_tokens = tokenize(clean)
    scopes: List[Tuple[str, str]] = []
    anon = 0
    for idx, m in enumerate(matches):
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
        kw = m.group("kw")
        body_tokens = tokenize(clean[m.end("kw") : end])
        attrs = tuple(tokenize(m.group("attrs") or ""))
        mods = tuple((m.group("mods") or "").split())
        line = clean.count("\n", 0, m.start("kw")) + 1
        if kw == "import":
            module.imports.extend(body_tokens)
            continue
        if kw in ("namespace", "section"):
            scopes.append((kw, body_tokens[0] if body_tokens else ""))
        elif kw == "end" and scopes:
            scopes.pop()
        prefix = ".".join(name for kind, name in scopes if kind == "namespace" and name)
        if kw in FROZEN_KINDS | THEOREM_KINDS | {"axiom", "opaque", "class", "instance"}:
            raw_name = body_tokens[0] if body_tokens and _IDENT_RE.fullmatch(body_tokens[0]) else ""
            if kw == "instance" or not raw_name:
                anon += 1
                raw_name = raw_name or f"_anonymous_{kw}_{anon}"
                rest = body_tokens
            else:
                rest = body_tokens[1:]
            if raw_name.startswith("_root_."):
                full = raw_name[len("_root_.") :]
            else:
                full = f"{prefix}.{raw_name}" if prefix else raw_name
            decl_tokens = (kw, raw_name) + tuple(rest)
        else:
            full = f"_{kw.lstrip('#')}_line_{line}"
            decl_tokens = (kw,) + tuple(body_tokens)
        module.declarations.append(Declaration(kw, full, mods, attrs, line, decl_tokens))
    return module


# ---------------------------------------------------------------------------------------
# Pillar 1: frozen-definition pinning
# ---------------------------------------------------------------------------------------


def canonical_definition_text(decl: Declaration) -> str:
    """Return the canonical form that gets hashed: modifiers, then tokens, joined by one space."""
    return " ".join(decl.modifiers + decl.tokens)


def _frozen_index(module: ParsedModule) -> Dict[str, List[Declaration]]:
    index: Dict[str, List[Declaration]] = {}
    for decl in module.declarations:
        if decl.kind in FROZEN_KINDS:
            index.setdefault(decl.name, []).append(decl)
    return index


def freeze_definitions(lean_text: str, names: Optional[Sequence[str]] = None) -> Dict[str, object]:
    """Build a manifest of SHA-256 digests for definitions in `lean_text`.

    If `names` is given, only those definitions are pinned, and each one must exist.
    Otherwise every `def`, `abbrev`, `structure` and `inductive` is pinned.
    """
    index = _frozen_index(parse_module(lean_text))
    wanted = sorted(index) if names is None else sorted(set(names))
    pins: Dict[str, Dict[str, object]] = {}
    for name in wanted:
        found = index.get(name, [])
        if len(found) != 1:
            raise GateG4Error(f"cannot pin {name!r}: found {len(found)} declarations")
        decl = found[0]
        pins[name] = {
            "kind": decl.kind,
            "sha256": sha256_hex(canonical_definition_text(decl)),
            "token_count": len(decl.tokens),
        }
    return {"schema": SCHEMA_MANIFEST, "definitions": pins}


def manifest_digest(manifest: Dict[str, object]) -> str:
    return sha256_hex(json.dumps(manifest, sort_keys=True, ensure_ascii=False, separators=(",", ":")))


def verify_frozen_definitions(lean_text: str, manifest: Dict[str, object]) -> Dict[str, object]:
    """Check `lean_text` against a manifest from `freeze_definitions`."""
    if manifest.get("schema") != SCHEMA_MANIFEST:
        raise GateG4Error(f"unsupported manifest schema {manifest.get('schema')!r}")
    pins = manifest.get("definitions")
    if not isinstance(pins, dict):
        raise GateG4Error("manifest has no definitions table")
    index = _frozen_index(parse_module(lean_text))
    findings: List[Dict[str, object]] = []
    checked: Dict[str, str] = {}
    for name in sorted(pins):
        pin = pins[name]
        found = index.get(name, [])
        if not found:
            findings.append({"code": FROZEN_DEF_MISSING, "decl": name, "detail": "pinned definition not found"})
            checked[name] = FROZEN_DEF_MISSING
            continue
        if len(found) > 1:
            findings.append({"code": FROZEN_DEF_DRIFT, "decl": name, "detail": f"{len(found)} declarations share this name"})
            checked[name] = FROZEN_DEF_DRIFT
            continue
        decl = found[0]
        actual = sha256_hex(canonical_definition_text(decl))
        if decl.kind != pin.get("kind") or actual != pin.get("sha256"):
            findings.append({
                "code": FROZEN_DEF_DRIFT,
                "decl": name,
                "detail": f"expected {pin.get('kind')} {pin.get('sha256')}, found {decl.kind} {actual}",
            })
            checked[name] = FROZEN_DEF_DRIFT
        else:
            checked[name] = "PASS"
    return {
        "status": "PASS" if not findings else "FAIL",
        "pinned": len(pins),
        "checked": checked,
        "findings": findings,
    }


# ---------------------------------------------------------------------------------------
# Pillar 2: statement-health classification
# ---------------------------------------------------------------------------------------


def _match_close(tokens: Sequence[str], start: int) -> int:
    """Return the index of the bracket that closes `tokens[start]`, or -1."""
    stack: List[str] = []
    for i in range(start, len(tokens)):
        tok = tokens[i]
        if tok in _OPEN:
            stack.append(_OPEN[tok])
        elif tok in _CLOSE:
            if not stack or stack[-1] != tok:
                return -1
            stack.pop()
            if not stack:
                return i
    return -1


def _top_level_positions(tokens: Sequence[str], wanted: frozenset) -> List[int]:
    depth = 0
    found: List[int] = []
    for i, tok in enumerate(tokens):
        if tok in _OPEN:
            depth += 1
        elif tok in _CLOSE:
            depth -= 1
        elif depth == 0 and tok in wanted:
            found.append(i)
    return found


def _strip_parens(tokens: Sequence[str]) -> Tuple[str, ...]:
    toks = tuple(tokens)
    while len(toks) >= 2 and toks[0] == "(" and _match_close(toks, 0) == len(toks) - 1:
        toks = toks[1:-1]
    return toks


def _split_top(tokens: Sequence[str], seps: frozenset) -> List[Tuple[str, ...]]:
    parts: List[Tuple[str, ...]] = []
    last = 0
    for pos in _top_level_positions(tokens, seps):
        parts.append(_strip_parens(tokens[last:pos]))
        last = pos + 1
    parts.append(_strip_parens(tokens[last:]))
    return parts


@dataclass(frozen=True)
class Binder:
    name: str
    type_tokens: Tuple[str, ...]
    is_hypothesis: bool
    is_instance: bool = False


def _is_prop_like(type_tokens: Sequence[str]) -> bool:
    return any(tok in _HYP_MARKERS for tok in type_tokens)


def _parse_binder_group(group: Sequence[str], opener: str) -> List[Binder]:
    inner = list(group[1:-1])
    if opener == "[":
        colon = _top_level_positions(inner, frozenset({":"}))
        name = inner[0] if colon and colon[0] == 1 else "_inst"
        ty = tuple(inner[colon[0] + 1 :]) if colon else tuple(inner)
        return [Binder(name, ty, False, True)]
    colon = _top_level_positions(inner, frozenset({":"}))
    if not colon:
        return [Binder(tok, (), False) for tok in inner if _IDENT_RE.fullmatch(tok) or tok == "_"]
    names = [tok for tok in inner[: colon[0]] if _IDENT_RE.fullmatch(tok) or tok == "_"]
    ty = _strip_parens(inner[colon[0] + 1 :])
    walrus = _top_level_positions(ty, frozenset({":="}))
    if walrus:
        ty = _strip_parens(ty[: walrus[0]])
    hyp = _is_prop_like(ty)
    return [Binder(name, ty, hyp) for name in names]


def _parse_leading_binders(tokens: Sequence[str]) -> Tuple[List[Binder], int]:
    binders: List[Binder] = []
    i = 0
    while i < len(tokens) and tokens[i] in ("(", "{", "[", "⦃"):
        j = _match_close(tokens, i)
        if j < 0:
            break
        binders.extend(_parse_binder_group(tokens[i : j + 1], tokens[i]))
        i = j + 1
    return binders, i


def _peel_quantifiers(statement: Sequence[str]) -> Tuple[List[Binder], List[Tuple[str, ...]], Tuple[str, ...]]:
    """Peel leading `∀ ..., ` prefixes and `P → ...` premises from a statement."""
    binders: List[Binder] = []
    premises: List[Tuple[str, ...]] = []
    cur = _strip_parens(statement)
    for _ in range(len(statement) + 1):
        if cur and cur[0] in _FORALLS:
            commas = _top_level_positions(cur, frozenset({","}))
            if not commas:
                break
            head = list(cur[1 : commas[0]])
            grouped, used = _parse_leading_binders(head)
            if used == len(head) and grouped:
                binders.extend(grouped)
            else:
                colon = _top_level_positions(head, frozenset({":"}))
                names = head[: colon[0]] if colon else head
                ty = _strip_parens(head[colon[0] + 1 :]) if colon else ()
                for nm in names:
                    if _IDENT_RE.fullmatch(nm):
                        binders.append(Binder(nm, ty, _is_prop_like(ty)))
            cur = _strip_parens(cur[commas[0] + 1 :])
            continue
        arrows = _top_level_positions(cur, _ARROWS)
        if arrows:
            premises.append(_strip_parens(cur[: arrows[0]]))
            cur = _strip_parens(cur[arrows[0] + 1 :])
            continue
        break
    return binders, premises, cur


def _relation(tokens: Sequence[str]) -> Optional[Tuple[Tuple[str, ...], str, Tuple[str, ...]]]:
    """Return `(lhs, op, rhs)` when the top level of `tokens` is a single binary relation."""
    toks = _strip_parens(tokens)
    if not toks or toks[0] in _NOT | _FORALLS | _EXISTS | {"fun", "λ"}:
        return None
    if _top_level_positions(toks, frozenset({"∧", "∨", "/\\", "\\/", "↔", "<->"} | _ARROWS)):
        iff = _top_level_positions(toks, frozenset({"↔", "<->"}))
        logic = _top_level_positions(toks, frozenset({"∧", "∨", "/\\", "\\/"} | _ARROWS))
        if len(iff) == 1 and not logic:
            return _strip_parens(toks[: iff[0]]), "↔", _strip_parens(toks[iff[0] + 1 :])
        return None
    rels = _top_level_positions(toks, frozenset(set(_REL_OPS) - {"↔", "<->"}))
    if len(rels) != 1:
        return None
    pos = rels[0]
    return _strip_parens(toks[:pos]), _REL_OPS[toks[pos]], _strip_parens(toks[pos + 1 :])


def _int_literal(tokens: Sequence[str]) -> Optional[int]:
    toks = _strip_parens(tokens)
    if len(toks) == 1 and toks[0].isdigit():
        return int(toks[0])
    if len(toks) == 2 and toks[0] == "-" and toks[1].isdigit():
        return -int(toks[1])
    return None


def _compare(a: int, op: str, b: int) -> Optional[bool]:
    table = {
        "=": a == b, "≠": a != b, "<": a < b, ">": a > b, "≤": a <= b, "≥": a >= b,
    }
    return table.get(op)


def _negated(tokens: Sequence[str]) -> Optional[Tuple[str, ...]]:
    toks = _strip_parens(tokens)
    if toks and toks[0] in _NOT:
        return _strip_parens(toks[1:])
    return None


def vacuity_reason(hyp: Sequence[str], nat_names: frozenset) -> Optional[str]:
    """Return why the hypothesis `hyp` can never hold, or None when no rule matches."""
    toks = _strip_parens(hyp)
    if toks == ("False",):
        return "hypothesis is False"
    conj = _split_top(toks, frozenset({"∧", "/\\"}))
    if len(conj) > 1:
        for part in conj:
            reason = vacuity_reason(part, nat_names)
            if reason:
                return f"conjunct: {reason}"
        for part in conj:
            neg = _negated(part)
            if neg is not None and neg in conj:
                return "conjunction contains both P and ¬P"
        return None
    neg = _negated(toks)
    if neg is not None:
        inner = _relation(neg)
        if neg == ("True",):
            return "hypothesis is ¬True"
        if inner and inner[1] in ("=", "≤", "≥", "↔") and inner[0] == inner[2]:
            return "hypothesis negates a reflexive relation"
        return None
    rel = _relation(toks)
    if rel is None:
        return None
    lhs, op, rhs = rel
    if op in ("≠", "<", ">") and lhs == rhs:
        return f"irreflexive relation {op} between identical sides"
    a, b = _int_literal(lhs), _int_literal(rhs)
    if a is not None and b is not None and _compare(a, op, b) is False:
        return f"numeric literals {a} {op} {b} is false"
    if op == "<" and b == 0 and len(lhs) == 1 and lhs[0] in nat_names:
        return f"{lhs[0]} : Nat cannot be < 0"
    if op == ">" and a == 0 and len(rhs) == 1 and rhs[0] in nat_names:
        return f"{rhs[0]} : Nat cannot be < 0"
    return None


def triviality_reason(concl: Sequence[str], hyps: Sequence[Tuple[str, ...]]) -> Optional[str]:
    toks = _strip_parens(concl)
    if toks == ("True",):
        return "conclusion is True"
    rel = _relation(toks)
    if rel and rel[1] in ("=", "≤", "≥", "↔") and rel[0] == rel[2]:
        return f"conclusion is reflexive ({rel[1]})"
    for hyp in hyps:
        if _strip_parens(hyp) == toks:
            return "conclusion restates a hypothesis (P → P)"
    return None


@dataclass
class TheoremInfo:
    name: str
    kind: str
    line: int
    binders: List[Binder]
    premises: List[Tuple[str, ...]]
    conclusion: Tuple[str, ...]
    proof_tokens: Tuple[str, ...]
    statement_tokens: Tuple[str, ...]


def _analyse_theorem(decl: Declaration) -> TheoremInfo:
    toks = decl.tokens[2:]
    stop = len(toks)
    depth = 0
    for i, tok in enumerate(toks):
        if tok in _OPEN:
            depth += 1
        elif tok in _CLOSE:
            depth -= 1
        elif depth == 0 and (tok == ":=" or tok == "where" or tok == "|"):
            stop = i
            break
    signature, proof = toks[:stop], toks[stop:]
    binders, used = _parse_leading_binders(signature)
    rest = signature[used:]
    statement = tuple(rest[1:]) if rest and rest[0] == ":" else tuple(rest)
    q_binders, premises, concl = _peel_quantifiers(statement)
    return TheoremInfo(
        decl.name, decl.kind, decl.line, binders + q_binders, premises, concl,
        tuple(proof), tuple(signature),
    )


def _strip_exists(tokens: Sequence[str]) -> Tuple[str, ...]:
    cur = _strip_parens(tokens)
    for _ in range(len(tokens) + 1):
        if cur and cur[0] in _EXISTS:
            commas = _top_level_positions(cur, frozenset({","}))
            if not commas:
                break
            cur = _strip_parens(cur[commas[0] + 1 :])
            continue
        conj = _split_top(cur, frozenset({"∧", "/\\"}))
        if len(conj) > 1:
            cur = conj[-1]
            continue
        break
    return cur


def _bound_side(rel: Tuple[Tuple[str, ...], str, Tuple[str, ...]]) -> Tuple[str, ...]:
    lhs, op, rhs = rel
    return rhs if op in ("<", "≤") else lhs


def _has_tightness_witness(info: TheoremInfo, rel, all_infos: Sequence[TheoremInfo]) -> Optional[str]:
    """Look for a sharpness witness for the bound `rel` asserted by `info`.

    Two pairings are accepted:
      * naming: another theorem named `<name>_sharp`, `_tight`, `_attained`, `_witness` or
        `_eq` whose conclusion is an equality, possibly under `∃`;
      * shape: another theorem whose conclusion is a non-reflexive equality, possibly under
        `∃`, and one side of that equality is token-identical to the bound value.
    """
    target = _bound_side(rel)
    short = info.name.rsplit(".", 1)[-1]
    for other in all_infos:
        if other is info:
            continue
        eq = _relation(_strip_exists(other.conclusion))
        if eq is None or eq[1] != "=" or eq[0] == eq[2]:
            continue
        other_short = other.name.rsplit(".", 1)[-1]
        if any(other_short == short + suffix for suffix in WITNESS_SUFFIXES):
            return other.name
        if target and (eq[0] == target or eq[2] == target):
            return other.name
    return None


def _decl_escapes(decl: Declaration) -> List[str]:
    hits = sorted({tok for tok in decl.tokens + decl.modifiers + decl.attributes if tok in ESCAPE_TOKENS})
    if decl.kind in ("axiom", "opaque"):
        hits = sorted(set(hits) | {decl.kind})
    return hits


def classify_theorem_tightness(
    lean_text: str,
    require_tightness_witness: bool = True,
    baseline_text: Optional[str] = None,
) -> Dict[str, object]:
    """Classify every theorem and lemma in `lean_text` and collect module-level escapes.

    When `baseline_text` is given, each baseline theorem is compared with the candidate
    theorem of the same name. A candidate is WEAKENED_SPEC if it was removed, turned into
    an `axiom`, or had an equality or sharp bound replaced by a weaker statement.
    """
    module = parse_module(lean_text)
    findings: List[Dict[str, object]] = []
    infos: List[TheoremInfo] = []
    by_name: Dict[str, Declaration] = {}
    for decl in module.declarations:
        by_name.setdefault(decl.name, decl)
        if decl.kind in THEOREM_KINDS:
            infos.append(_analyse_theorem(decl))
        escapes = _decl_escapes(decl)
        if escapes and decl.kind not in THEOREM_KINDS:
            findings.append({
                "code": UNPROVEN_ESCAPE, "decl": decl.name,
                "detail": "escape tokens: " + ", ".join(escapes),
            })
    stray = sorted({tok for tok in module.stray_tokens if tok in ESCAPE_TOKENS})
    if stray:
        findings.append({"code": UNPROVEN_ESCAPE, "decl": "_preamble", "detail": "escape tokens: " + ", ".join(stray)})

    baseline: Dict[str, TheoremInfo] = {}
    if baseline_text is not None:
        for decl in parse_module(baseline_text).declarations:
            if decl.kind in THEOREM_KINDS:
                baseline[decl.name] = _analyse_theorem(decl)

    theorems: List[Dict[str, object]] = []
    for info in infos:
        codes: List[Tuple[str, str]] = []
        decl = by_name[info.name]
        escapes = _decl_escapes(decl)
        if escapes:
            codes.append((UNPROVEN_ESCAPE, "escape tokens: " + ", ".join(escapes)))
        nat_names = frozenset(b.name for b in info.binders if _strip_parens(b.type_tokens) and _strip_parens(b.type_tokens)[0] in _NAT_TYPES and len(_strip_parens(b.type_tokens)) == 1)
        hyp_types = [b.type_tokens for b in info.binders if b.is_hypothesis] + list(info.premises)
        for hyp in hyp_types:
            reason = vacuity_reason(hyp, nat_names)
            if reason:
                codes.append((VACUOUS_FALSE_HYP, reason))
                break
        trivial = triviality_reason(info.conclusion, hyp_types)
        base = baseline.get(info.name)
        if base is not None and base.statement_tokens != info.statement_tokens:
            weak = _weakening_reason(base, info, trivial)
            if weak:
                codes.append((WEAKENED_SPEC, weak))
        if trivial:
            codes.append((TRIVIAL_CONCLUSION, trivial))
        rel = _relation(info.conclusion)
        witness = None
        if rel and rel[1] in _BOUND_OPS and not trivial:
            witness = _has_tightness_witness(info, rel, infos)
            if witness is None and require_tightness_witness:
                codes.append((MISSING_TIGHTNESS_WITNESS, f"bound {rel[1]} has no equality or attainment witness in this module"))
        used = set(info.proof_tokens) | set(info.conclusion)
        for b in info.binders:
            used |= set(b.type_tokens)
        for p in info.premises:
            used |= set(p)
        unused = sorted(b.name for b in info.binders if not b.is_instance and b.name not in ("_", "") and b.name not in used)
        klass = _primary(code for code, _ in codes)
        for code, detail in codes:
            findings.append({"code": code, "decl": info.name, "detail": detail})
        theorems.append({
            "name": info.name,
            "kind": info.kind,
            "line": info.line,
            "class": klass,
            "codes": sorted({code for code, _ in codes}),
            "hypotheses": len(hyp_types),
            "value_binders": sum(1 for b in info.binders if not b.is_hypothesis and not b.is_instance),
            "conclusion": " ".join(info.conclusion),
            "tightness_witness": witness,
            "unused_binders": unused,
        })

    present = {info.name for info in infos}
    for name in sorted(baseline):
        if name in present:
            continue
        decl = by_name.get(name)
        how = f"theorem replaced by {decl.kind}" if decl is not None else "theorem removed"
        findings.append({"code": WEAKENED_SPEC, "decl": name, "detail": how})

    codes_all = sorted({f["code"] for f in findings})
    return {
        "schema": SCHEMA_REPORT,
        "status": "PASS" if not findings else "FAIL",
        "class": _primary(codes_all),
        "codes": codes_all,
        "imports": list(module.imports),
        "theorems": theorems,
        "findings": sorted(findings, key=lambda f: (str(f["decl"]), str(f["code"]), str(f["detail"]))),
    }


def _weakening_reason(base: TheoremInfo, cand: TheoremInfo, trivial: Optional[str]) -> Optional[str]:
    base_rel = _relation(base.conclusion)
    if triviality_reason(base.conclusion, [b.type_tokens for b in base.binders if b.is_hypothesis] + base.premises):
        return None
    if trivial:
        return f"statement weakened to a trivial conclusion ({trivial})"
    cand_rel = _relation(cand.conclusion)
    if base_rel is None or cand_rel is None:
        return None
    strength = {"=": 3, "<": 2, ">": 2, "≤": 1, "≥": 1}
    b_op, c_op = base_rel[1], cand_rel[1]
    if b_op in strength and c_op in strength and strength[c_op] < strength[b_op]:
        return f"relation weakened from {b_op} to {c_op}"
    return None


def _primary(codes) -> str:
    present = set(codes)
    for code in CLASS_PRIORITY:
        if code in present:
            return code
    return CLEAN_NON_VACUOUS


# ---------------------------------------------------------------------------------------
# Combined gate
# ---------------------------------------------------------------------------------------


def gate_g4_check(
    lean_text: str,
    manifest: Optional[Dict[str, object]] = None,
    baseline_text: Optional[str] = None,
    require_tightness_witness: bool = True,
) -> Dict[str, object]:
    """Run frozen-definition pinning (when a manifest is given) and statement classification."""
    report = classify_theorem_tightness(lean_text, require_tightness_witness, baseline_text)
    findings = list(report["findings"])
    frozen = None
    if manifest is not None:
        frozen = verify_frozen_definitions(lean_text, manifest)
        findings.extend(frozen["findings"])
    codes = sorted({f["code"] for f in findings})
    return {
        "schema": SCHEMA_REPORT,
        "status": "PASS" if not findings else "FAIL",
        "class": _primary(codes),
        "codes": codes,
        "frozen": frozen,
        "imports": report["imports"],
        "theorems": report["theorems"],
        "findings": sorted(findings, key=lambda f: (str(f["decl"]), str(f["code"]), str(f["detail"]))),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    """Command line entry point.

    python3 -m verge.gate_g4 freeze FILE.lean [NAME ...]
    python3 -m verge.gate_g4 check FILE.lean [--manifest M.json] [--baseline OLD.lean] [--no-witness]
    """
    args = list(sys.argv[1:] if argv is None else argv)
    if len(args) < 2 or args[0] not in ("freeze", "check"):
        print(main.__doc__, file=sys.stderr)
        return 2
    text = Path(args[1]).read_text(encoding="utf-8")
    if args[0] == "freeze":
        print(json.dumps(freeze_definitions(text, args[2:] or None), indent=2, sort_keys=True, ensure_ascii=False))
        return 0
    manifest = baseline = None
    witness = True
    rest = args[2:]
    while rest:
        flag = rest.pop(0)
        if flag == "--manifest" and rest:
            manifest = json.loads(Path(rest.pop(0)).read_text(encoding="utf-8"))
        elif flag == "--baseline" and rest:
            baseline = Path(rest.pop(0)).read_text(encoding="utf-8")
        elif flag == "--no-witness":
            witness = False
        else:
            print(f"unknown argument {flag!r}", file=sys.stderr)
            return 2
    result = gate_g4_check(text, manifest, baseline, witness)
    print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
