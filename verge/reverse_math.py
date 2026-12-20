"""
Suite C (M9 + DI-1): checked equational proofs, their axiom footprints, finite structures
that separate axioms from goals, and the DI-1 size-and-axiom admission rule.

What this module computes:

* A term language (TERM_GRAMMAR): variables, the constants 0 and 1, binary + and *, and
  unary - (additive inverse), with a parser (parse_expr) and a printer (format_expr).
* AXIOM_SCHEMAS: each axiom label is one equation over the pattern variables a, b, c.
* check_proof_term: a step "lhs = rhs by L" is accepted exactly when rhs is lhs with ONE
  subterm occurrence replaced by ONE instance of the equation of L, read left-to-right or
  right-to-left. REFL means both sides are the same term. Steps must chain from the
  goal's left side to the goal's right side. Expressions are compared as parsed terms.
* extract_footprint: the labels cited by one checked proof (its footprint) and the
  ambient labels it does not cite (pruned). These are properties of the given proof; the
  footprint is not claimed to be a smallest axiom set for the theorem.
* Necessity of a footprint label L: a finite structure in which every other footprint
  label holds and the goal fails. If one exists the goal is not derivable from the other
  footprint labels (soundness of equational logic). Independence of a pruned label P: a
  finite structure in which every footprint label holds and P fails. Both are searched
  for in a fixed, finite list of structures (MODEL_SEARCH_SPACE); every reported
  structure is checked over all assignments for each label claimed to hold, and at a
  stated assignment for each equation claimed to fail. When the search finds nothing,
  the status is NOT_SHOWN; that is a statement about the searched list only.
* di1_decide / di1_compare: the rule of the Lean predicate VergeCore.DI1Admitted
  (candidate strictly smaller AND candidate footprint contained in the base footprint),
  applied to two checked proofs of one goal. Size is the number of proof steps.

The proofs are built by small rewriting helpers (and, for P3, by a ring normaliser) and
are then judged only by check_proof_term; nothing the builders do is trusted. In the
certificate each step is stored as {axiom, at, old, new} (STEP_FORMAT), which
tests/test_verge_independent.py re-checks with its own code.
"""

from __future__ import annotations

from itertools import product
import re

from verge.exact import require

# --------------------------------------------------------------------------------------
# Term language
# --------------------------------------------------------------------------------------

TERM_GRAMMAR = (
    "expr := prod ('+' prod)* ; prod := unary ('*' unary)* ; unary := '-' unary | atom ; "
    "atom := NAME | '0' | '1' | '(' expr ')'. '+' and '*' group to the left and '*' binds "
    "tighter than '+'; a prefix '-' applies to the unary expression after it, so -y*x is "
    "(-y)*x. NAME is an ASCII letter or underscore followed by ASCII letters, digits or "
    "underscores. The only numerals are 0 and 1. Spaces, tabs and line breaks between "
    "tokens are ignored. There is no binary minus. Inputs nested deeper than 100 "
    "parentheses or unary minus signs, or whose term tree is higher than 300, are rejected."
)

MAX_NESTING = 100
MAX_DEPTH = 300

_LETTERS = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_"
_NAME_CHARS = _LETTERS + "0123456789"
_SPACE = " \t\r\n"

ZERO = ("zero",)
ONE = ("one",)


def var(name: str) -> tuple:
    return ("var", name)


def add(a: tuple, b: tuple) -> tuple:
    return ("add", a, b)


def mul(a: tuple, b: tuple) -> tuple:
    return ("mul", a, b)


def neg(a: tuple) -> tuple:
    return ("neg", a)


class ExprError(ValueError):
    """Raised when a string is not an expression or equation of the term language."""


_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*|[0-9]+|[^ \t\r\n]")


def _tokenize(text: object) -> list[str]:
    if not isinstance(text, str):
        raise ExprError(f"expression must be a string, got {type(text).__name__}")
    out = _TOKEN_RE.findall(text)
    for tok in out:
        ch = tok[0]
        if ch in _LETTERS or tok in ("+", "*", "-", "(", ")", "0", "1"):
            continue
        if ch in "0123456789":
            raise ExprError(f"numeral {tok!r}: the only numerals are 0 and 1")
        raise ExprError(f"character {ch!r} is not part of the term language")
    return out


class _Parser:
    def __init__(self, tokens: list[str]) -> None:
        self.toks = tokens
        self.n = len(tokens)
        self.pos = 0
        self.nesting = 0

    def peek(self) -> str | None:
        return self.toks[self.pos] if self.pos < self.n else None

    def take(self) -> str:
        if self.pos >= self.n:
            raise ExprError("unexpected end of expression")
        self.pos += 1
        return self.toks[self.pos - 1]

    def enter(self) -> None:
        self.nesting += 1
        if self.nesting > MAX_NESTING:
            raise ExprError(f"nesting deeper than {MAX_NESTING}")

    def expr(self) -> tuple:
        t = self.prod()
        toks, n = self.toks, self.n
        while self.pos < n and toks[self.pos] == "+":
            self.pos += 1
            t = ("add", t, self.prod())
        return t

    def prod(self) -> tuple:
        t = self.unary()
        toks, n = self.toks, self.n
        while self.pos < n and toks[self.pos] == "*":
            self.pos += 1
            t = ("mul", t, self.unary())
        return t

    def unary(self) -> tuple:
        if self.pos < self.n and self.toks[self.pos] == "-":
            self.pos += 1
            self.enter()
            t = ("neg", self.unary())
            self.nesting -= 1
            return t
        return self.atom()

    def atom(self) -> tuple:
        tok = self.take()
        if tok == "(":
            self.enter()
            t = self.expr()
            self.nesting -= 1
            if self.take() != ")":
                raise ExprError("expected ')'")
            return t
        if tok == "0":
            return ZERO
        if tok == "1":
            return ONE
        if tok[0] in _LETTERS:
            return ("var", tok)
        raise ExprError(f"unexpected token {tok!r}")


def parse_expr(text: str) -> tuple:
    """Parse one expression of TERM_GRAMMAR into a term tuple; raise ExprError otherwise."""
    p = _Parser(_tokenize(text))
    if not p.toks:
        raise ExprError("empty expression")
    t = p.expr()
    if p.pos != p.n:
        raise ExprError(f"unexpected token {p.toks[p.pos]!r} after a complete expression")
    if term_depth(t) > MAX_DEPTH:
        raise ExprError(f"term deeper than {MAX_DEPTH}")
    return t


def term_depth(t: tuple) -> int:
    """Height of the term tree (a leaf has height 1), computed without recursion."""
    best = 0
    stack = [(t, 1)]
    while stack:
        u, d = stack.pop()
        if d > best:
            best = d
        if u[0] in ("add", "mul", "neg"):
            stack.extend((c, d + 1) for c in u[1:])
    return best


def parse_equation(text: str) -> tuple[tuple, tuple]:
    """Parse "lhs = rhs" (exactly one '=')."""
    if not isinstance(text, str) or text.count("=") != 1:
        raise ExprError("an equation needs exactly one '='")
    left, right = text.split("=")
    return parse_expr(left), parse_expr(right)


def format_expr(t: tuple) -> str:
    """Print a term so that parse_expr gives it back; parentheses only where needed."""
    kind = t[0]
    if kind == "var":
        return t[1]
    if kind == "zero":
        return "0"
    if kind == "one":
        return "1"
    if kind == "neg":
        inner = t[1]
        s = format_expr(inner)
        return "-" + (s if inner[0] in ("var", "zero", "one") else f"({s})")
    left, right = t[1], t[2]
    ls, rs = format_expr(left), format_expr(right)
    if kind == "add":
        if right[0] == "add":
            rs = f"({rs})"
        return f"{ls} + {rs}"
    if left[0] == "add":
        ls = f"({ls})"
    if right[0] in ("add", "mul"):
        rs = f"({rs})"
    return f"{ls}*{rs}"


def format_equation(eq: tuple[tuple, tuple]) -> str:
    return f"{format_expr(eq[0])} = {format_expr(eq[1])}"


def term_variables(t: tuple, acc: list[str] | None = None) -> list[str]:
    """Variable names of t in first-occurrence order (left to right)."""
    acc = [] if acc is None else acc
    if t[0] == "var":
        if t[1] not in acc:
            acc.append(t[1])
    else:
        for child in t[1:]:
            term_variables(child, acc)
    return acc


def _at(t: tuple, path: tuple) -> tuple:
    for i in path:
        t = t[i]
    return t


def _put(t: tuple, path: tuple, new: tuple) -> tuple:
    if not path:
        return new
    i = path[0]
    return t[:i] + (_put(t[i], path[1:], new),) + t[i + 1:]


def _size(t: tuple) -> int:
    if t[0] in ("var", "zero", "one"):
        return 1
    return 1 + sum(_size(c) for c in t[1:])


# --------------------------------------------------------------------------------------
# Axiom schemas and the step rule
# --------------------------------------------------------------------------------------

AXIOM_SCHEMAS = {
    "ADD_ASSOC": "(a + b) + c = a + (b + c)",
    "ADD_COMM": "a + b = b + a",
    "ADD_ZERO": "a + 0 = a",
    "ADD_INV": "a + -a = 0",
    "MUL_ASSOC": "(a*b)*c = a*(b*c)",
    "MUL_COMM": "a*b = b*a",
    "MUL_ONE": "a*1 = a",
    "DISTRIB": "a*(b + c) = a*b + a*c",
}

ALL_AXIOMS = list(AXIOM_SCHEMAS)

REFL = "REFL"

STEP_RULE = (
    "A step {lhs, rhs, axiom: L} is accepted exactly when rhs is lhs with one subterm "
    "occurrence s replaced by a term t such that (s, t) or (t, s) is (sigma(left), "
    "sigma(right)) for the equation left = right of L and one substitution sigma of terms "
    "for its pattern variables. axiom REFL means lhs and rhs are the same term. The first "
    "lhs is the goal's left side, each lhs is the previous rhs, the last rhs is the goal's "
    "right side, and every label is in the ambient list. Expressions are compared as parsed "
    "terms, so spacing does not matter."
)

_SCHEMA_TERMS = {label: parse_equation(text) for label, text in AXIOM_SCHEMAS.items()}


def _match(pattern: tuple, t: tuple, binding: dict) -> bool:
    if pattern[0] == "var":
        name = pattern[1]
        if name in binding:
            return binding[name] == t
        binding[name] = t
        return True
    if pattern[0] != t[0] or len(pattern) != len(t):
        return False
    return all(_match(p, c, binding) for p, c in zip(pattern[1:], t[1:]))


def _subst(pattern: tuple, binding: dict) -> tuple:
    if pattern[0] == "var":
        return binding[pattern[1]]
    if pattern[0] in ("zero", "one"):
        return pattern
    return (pattern[0],) + tuple(_subst(p, binding) for p in pattern[1:])


def _is_instance(label: str, s: tuple, t: tuple) -> bool:
    left, right = _SCHEMA_TERMS[label]
    for a, b in ((left, right), (right, left)):
        binding: dict = {}
        if _match(a, s, binding) and _match(b, t, binding):
            return True
    return False


def _all_subterms(t: tuple) -> list[tuple]:
    out = [t]
    if t[0] in ("add", "mul", "neg"):
        for child in t[1:]:
            out.extend(_all_subterms(child))
    return out


def is_single_rewrite(lhs: tuple, rhs: tuple, label: str) -> bool:
    """True when rhs is lhs with one subterm occurrence replaced by one instance of label."""
    if lhs == rhs:
        return any(_is_instance(label, s, s) for s in _all_subterms(lhs))
    l, r = lhs, rhs
    while True:
        if _is_instance(label, l, r):
            return True
        if l[0] != r[0] or l[0] in ("var", "zero", "one"):
            return False
        differing = [i for i in range(1, len(l)) if l[i] != r[i]]
        if len(differing) != 1:
            return False
        l, r = l[differing[0]], r[differing[0]]


def _ambient_problem(axioms: object) -> str | None:
    if isinstance(axioms, (set, frozenset)):
        items = sorted(axioms, key=repr)
    elif isinstance(axioms, (list, tuple)):
        items = list(axioms)
    else:
        return f"AMBIENT_NOT_A_LIST:{type(axioms).__name__}"
    seen: list[str] = []
    for label in items:
        if label == REFL:
            return "REFL_IN_AMBIENT"
        if not isinstance(label, str) or label not in AXIOM_SCHEMAS:
            return f"UNKNOWN_AMBIENT_LABEL:{label!r}"
        if label in seen:
            return f"DUPLICATE_AMBIENT_LABEL:{label}"
        seen.append(label)
    return None


def _check(available_axioms: object, term: object) -> tuple[bool, str, dict | None]:
    problem = _ambient_problem(available_axioms)
    if problem is not None:
        return (False, problem, None)
    available = set(available_axioms)  # type: ignore[arg-type]
    if not isinstance(term, dict):
        return (False, "TERM_NOT_A_DICT", None)
    for key in ("goal_lhs", "goal_rhs", "steps"):
        if key not in term:
            return (False, f"MISSING_KEY:{key}", None)
    steps = term["steps"]
    if not isinstance(steps, list) or not steps:
        return (False, "EMPTY_STEPS", None)
    cache: dict[str, tuple] = {}

    def parsed(text: object) -> tuple:
        if isinstance(text, str) and text in cache:
            return cache[text]
        t = parse_expr(text)  # type: ignore[arg-type]
        cache[text] = t  # type: ignore[index]
        return t

    try:
        goal_lhs = parsed(term["goal_lhs"])
        goal_rhs = parsed(term["goal_rhs"])
    except ExprError as exc:
        return (False, f"GOAL_PARSE_ERROR:{exc}", None)
    cur = goal_lhs
    used: list[str] = []
    for idx, st in enumerate(steps):
        if not isinstance(st, dict) or any(k not in st for k in ("lhs", "rhs", "axiom")):
            return (False, f"MALFORMED_STEP_{idx}", None)
        try:
            lhs = parsed(st["lhs"])
            rhs = parsed(st["rhs"])
        except ExprError as exc:
            return (False, f"STEP_{idx}_PARSE_ERROR:{exc}", None)
        if lhs != cur:
            return (False, "START_MISMATCH" if idx == 0 else f"CHAIN_BREAK_AT_{idx}", None)
        label = st["axiom"]
        if label == REFL:
            if lhs != rhs:
                return (False, f"REFL_SIDES_DIFFER_AT_{idx}", None)
        elif not isinstance(label, str) or label not in AXIOM_SCHEMAS:
            return (False, f"UNKNOWN_LABEL_AT_{idx}:{label!r}", None)
        elif label not in available:
            return (False, f"MISSING_AXIOM:{label}", None)
        elif not is_single_rewrite(lhs, rhs, label):
            return (False, f"STEP_{idx}_NOT_ONE_INSTANCE_OF:{label}", None)
        elif label not in used:
            used.append(label)
        cur = rhs
    if cur != goal_rhs:
        return (False, "END_MISMATCH", None)
    info = {"goal": (goal_lhs, goal_rhs), "footprint": sorted(used), "step_count": len(steps)}
    return (True, "OK", info)


def check_proof_term(available_axioms: object, term: object) -> tuple[bool, str]:
    """
    Check a proof term under a list (or set) of ambient labels. Returns (True, "OK") or
    (False, reason). Never raises: malformed input gives (False, reason).
    """
    ok, reason, _info = _check(available_axioms, term)
    return (ok, reason)


def _term_name(term: object) -> str:
    if isinstance(term, dict) and isinstance(term.get("name"), str):
        return term["name"]
    return "<unnamed>"


def extract_footprint(ambient_axioms: object, term: object) -> dict:
    """
    Check the proof and return its footprint (labels its steps cite) and the ambient
    labels it does not cite (pruned). Raises ValueError when the proof is not accepted.
    """
    ok, reason, info = _check(ambient_axioms, term)
    if not ok or info is None:
        raise ValueError(f"proof {_term_name(term)} rejected: {reason}")
    ambient = list(ambient_axioms) if not isinstance(ambient_axioms, (set, frozenset)) else sorted(ambient_axioms)
    footprint = info["footprint"]
    pruned = [a for a in ambient if a not in footprint]
    return {
        "name": _term_name(term),
        "statement": format_equation(info["goal"]),
        "ambient_axioms": ambient,
        "footprint": footprint,
        "pruned_axioms": pruned,
        "pruned_count": len(pruned),
        "step_count": info["step_count"],
    }


def extract_minimal_footprint(ambient_axioms: object, term: object) -> dict:
    """Former name of extract_footprint, kept for callers. The result is not claimed minimal."""
    return extract_footprint(ambient_axioms, term)


# --------------------------------------------------------------------------------------
# Finite structures
# --------------------------------------------------------------------------------------
# A structure is a dict {"size": n, "zero": z, "one": o, "neg": [n], "add": [[n]*n],
# "mul": [[n]*n]} on the carrier {0, ..., n-1}. An equation holds in it when both sides
# are equal for every assignment of carrier elements to its variables.


def validate_model(model: object) -> None:
    require(isinstance(model, dict), "structure is not a dict")
    n = model.get("size")  # type: ignore[union-attr]
    require(isinstance(n, int) and not isinstance(n, bool) and n >= 1, "structure size is not a positive int")

    def elem(v: object) -> bool:
        return isinstance(v, int) and not isinstance(v, bool) and 0 <= v < n  # type: ignore[operator]

    require(elem(model["zero"]) and elem(model["one"]), "constants out of range")  # type: ignore[index]
    require(isinstance(model["neg"], list) and len(model["neg"]) == n, "neg table shape")  # type: ignore[index]
    require(all(elem(v) for v in model["neg"]), "neg table entries")  # type: ignore[index]
    for op in ("add", "mul"):
        table = model[op]  # type: ignore[index]
        require(isinstance(table, list) and len(table) == n, f"{op} table shape")
        for row in table:
            require(isinstance(row, list) and len(row) == n and all(elem(v) for v in row), f"{op} table entries")


def evaluate(t: tuple, model: dict, env: dict) -> int:
    kind = t[0]
    if kind == "var":
        return env[t[1]]
    if kind == "zero":
        return model["zero"]
    if kind == "one":
        return model["one"]
    if kind == "neg":
        return model["neg"][evaluate(t[1], model, env)]
    a = evaluate(t[1], model, env)
    b = evaluate(t[2], model, env)
    return model[kind][a][b]


def _variables_of_equation(eq: tuple[tuple, tuple]) -> list[str]:
    return term_variables(eq[1], term_variables(eq[0]))


def _compile(t: tuple, model: dict, names: list[str]):
    """A function of a tuple of carrier elements (one per name) that evaluates t in model."""
    kind = t[0]
    if kind == "var":
        i = names.index(t[1])
        return lambda v: v[i]
    if kind in ("zero", "one"):
        c = model[kind]
        return lambda v: c
    if kind == "neg":
        f = _compile(t[1], model, names)
        table = model["neg"]
        return lambda v: table[f(v)]
    f, g = _compile(t[1], model, names), _compile(t[2], model, names)
    op = model[kind]
    return lambda v: op[f(v)][g(v)]


def first_failure(model: dict, eq: tuple[tuple, tuple]) -> dict | None:
    """The first assignment (in lexicographic order of values, variables in first-occurrence
    order) at which the two sides differ, or None if the equation holds."""
    names = _variables_of_equation(eq)
    f, g = _compile(eq[0], model, names), _compile(eq[1], model, names)
    for values in product(range(model["size"]), repeat=len(names)):
        if f(values) != g(values):
            return dict(zip(names, values))
    return None


def axiom_holds(model: dict, label: str) -> bool:
    return first_failure(model, _SCHEMA_TERMS[label]) is None


def _fails_at(model: dict, eq: tuple[tuple, tuple], env: dict) -> bool:
    return evaluate(eq[0], model, env) != evaluate(eq[1], model, env)


def _modular(n: int, *, zero: int = 0, one: int = 1, neg_fn=None, mul_fn=None) -> dict:
    neg_fn = neg_fn or (lambda x: (-x) % n)
    mul_fn = mul_fn or (lambda x, y: (x * y) % n)
    return {
        "size": n,
        "zero": zero,
        "one": one,
        "neg": [neg_fn(x) % n for x in range(n)],
        "add": [[(x + y) % n for y in range(n)] for x in range(n)],
        "mul": [[mul_fn(x, y) % n for y in range(n)] for x in range(n)],
    }


def _upper_triangular_z3() -> dict:
    # Upper-triangular 2x2 matrices [[p, q], [0, r]] over Z/3, element index 9p + 3q + r.
    elems = [(p, q, r) for p in range(3) for q in range(3) for r in range(3)]
    index = {e: i for i, e in enumerate(elems)}

    def m_add(u: tuple, v: tuple) -> tuple:
        return ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3, (u[2] + v[2]) % 3)

    def m_mul(u: tuple, v: tuple) -> tuple:
        return ((u[0] * v[0]) % 3, (u[0] * v[1] + u[1] * v[2]) % 3, (u[2] * v[2]) % 3)

    return {
        "size": 27,
        "zero": index[(0, 0, 0)],
        "one": index[(1, 0, 1)],
        "neg": [index[((-e[0]) % 3, (-e[1]) % 3, (-e[2]) % 3)] for e in elems],
        "add": [[index[m_add(u, v)] for v in elems] for u in elems],
        "mul": [[index[m_mul(u, v)] for v in elems] for u in elems],
    }


def _s3_zero_product() -> dict:
    # Permutations of {0,1,2} in lexicographic order; + is composition (u+v)(i) = u(v(i)).
    perms = [p for p in product(range(3), repeat=3) if len(set(p)) == 3]
    index = {p: i for i, p in enumerate(perms)}

    def compose(u: tuple, v: tuple) -> tuple:
        return tuple(u[v[i]] for i in range(3))

    def inverse(u: tuple) -> tuple:
        out = [0, 0, 0]
        for i in range(3):
            out[u[i]] = i
        return tuple(out)

    ident = index[(0, 1, 2)]
    return {
        "size": 6,
        "zero": ident,
        "one": ident,
        "neg": [index[inverse(p)] for p in perms],
        "add": [[index[compose(u, v)] for v in perms] for u in perms],
        "mul": [[ident] * 6 for _ in perms],
    }


def _two_element_structures() -> list[tuple[str, dict]]:
    out = []
    k = 0
    for zero, one in product(range(2), repeat=2):
        for neg_t in product(range(2), repeat=2):
            for add_t in product(range(2), repeat=4):
                for mul_t in product(range(2), repeat=4):
                    out.append(
                        (
                            f"C2_{k:04d}",
                            {
                                "size": 2,
                                "zero": zero,
                                "one": one,
                                "neg": list(neg_t),
                                "add": [list(add_t[0:2]), list(add_t[2:4])],
                                "mul": [list(mul_t[0:2]), list(mul_t[2:4])],
                            },
                        )
                    )
                    k += 1
    return out


class ModelSearch:
    """Search the fixed list MODEL_SEARCH_SPACE; caches which labels hold in each structure."""

    def __init__(self) -> None:
        self.candidates: list[tuple[str, str, dict]] = [
            (mid, "2-element structure, tables as given", m) for mid, m in _two_element_structures()
        ] + _named_structures()
        self._holds: dict[tuple[int, str], bool] = {}

    def holds(self, i: int, label: str) -> bool:
        key = (i, label)
        if key not in self._holds:
            self._holds[key] = axiom_holds(self.candidates[i][2], label)
        return self._holds[key]

    def find(self, hold: list[str], fail: tuple[tuple, tuple]) -> tuple[str, str, dict, dict] | None:
        """First structure in which every label of hold holds and the equation fail fails."""
        for i, (mid, desc, model) in enumerate(self.candidates):
            if all(self.holds(i, label) for label in hold):
                env = first_failure(model, fail)
                if env is not None:
                    return (mid, desc, model, env)
        return None


# --------------------------------------------------------------------------------------
# Building proofs: rewrite one subterm at a time, then let the checker judge the result
# --------------------------------------------------------------------------------------


class _Chain:
    def __init__(self, start: tuple) -> None:
        self.term = start
        self.steps: list[tuple[tuple, tuple, str]] = []

    def rw(self, path: tuple, label: str, reverse: bool = False, extra: dict | None = None) -> None:
        left, right = _SCHEMA_TERMS[label]
        if reverse:
            left, right = right, left
        binding = dict(extra or {})
        sub = _at(self.term, path)
        require(_match(left, sub, binding), f"builder: {label} does not match {format_expr(sub)}")
        after = _put(self.term, path, _subst(right, binding))
        self.steps.append((self.term, after, label))
        self.term = after

    def splice_reversed(self, path: tuple, sub_steps: list[tuple[tuple, tuple, str]]) -> None:
        """Apply, at path, the steps of a standalone chain in reverse order."""
        for before, after, label in reversed(sub_steps):
            require(_at(self.term, path) == after, "builder: splice mismatch")
            new = _put(self.term, path, before)
            self.steps.append((self.term, new, label))
            self.term = new


def _sub(ch: _Chain, path: tuple) -> tuple:
    return _at(ch.term, path)


# Derived rewrites. Each one is a fixed sequence of axiom steps at a position.


def _m_inv_left(ch: _Chain, p: tuple) -> None:
    """-a + a -> 0 without ADD_COMM (9 steps)."""
    b = _sub(ch, p)
    ch.rw(p, "ADD_ZERO", reverse=True)
    ch.rw(p + (2,), "ADD_INV", reverse=True, extra={"a": b})
    ch.rw(p, "ADD_ASSOC", reverse=True)
    q = p + (1,)
    ch.rw(q, "ADD_ASSOC")
    ch.rw(q + (2,), "ADD_ASSOC", reverse=True)
    ch.rw(q + (2, 1), "ADD_INV")
    ch.rw(q, "ADD_ASSOC", reverse=True)
    ch.rw(q + (1,), "ADD_ZERO")
    ch.rw(p, "ADD_INV")


def _m_zero_left(ch: _Chain, p: tuple) -> None:
    """0 + a -> a without ADD_COMM (12 steps)."""
    a = _sub(ch, p)[2]
    ch.rw(p + (1,), "ADD_INV", reverse=True, extra={"a": a})
    ch.rw(p, "ADD_ASSOC")
    _m_inv_left(ch, p + (2,))
    ch.rw(p, "ADD_ZERO")


def _m_zero_left_comm(ch: _Chain, p: tuple) -> None:
    """0 + a -> a with ADD_COMM (2 steps)."""
    ch.rw(p, "ADD_COMM")
    ch.rw(p, "ADD_ZERO")


def _m_mul_zero(ch: _Chain, p: tuple) -> None:
    """a*0 -> 0 (6 steps; ADD_ZERO, ADD_INV, ADD_ASSOC, DISTRIB)."""
    s = _sub(ch, p)
    ch.rw(p, "ADD_ZERO", reverse=True)
    ch.rw(p + (2,), "ADD_INV", reverse=True, extra={"a": s})
    ch.rw(p, "ADD_ASSOC", reverse=True)
    ch.rw(p + (1,), "DISTRIB", reverse=True)
    ch.rw(p + (1, 2), "ADD_ZERO")
    ch.rw(p, "ADD_INV")


def _m_neg_mul_right(ch: _Chain, p: tuple, comm: bool) -> None:
    """a*(-b) -> -(a*b)."""
    s = _sub(ch, p)
    ab = mul(s[1], s[2][1])
    ch.rw(p, "ADD_ZERO", reverse=True)
    ch.rw(p + (2,), "ADD_INV", reverse=True, extra={"a": ab})
    ch.rw(p, "ADD_ASSOC", reverse=True)
    ch.rw(p + (1,), "DISTRIB", reverse=True)
    if comm:
        ch.rw(p + (1, 2), "ADD_COMM")
        ch.rw(p + (1, 2), "ADD_INV")
    else:
        _m_inv_left(ch, p + (1, 2))
    _m_mul_zero(ch, p + (1,))
    if comm:
        _m_zero_left_comm(ch, p)
    else:
        _m_zero_left(ch, p)


def _m_neg_add(ch: _Chain, p: tuple) -> None:
    """-(a + b) -> -a + -b (uses ADD_COMM)."""
    s = _sub(ch, p)
    a, b = s[1][1], s[1][2]
    z = _Chain(add(add(neg(a), neg(b)), add(a, b)))
    z.rw((), "ADD_ASSOC")
    z.rw((2, 2), "ADD_COMM")
    z.rw((2,), "ADD_ASSOC", reverse=True)
    z.rw((2, 1), "ADD_COMM")
    z.rw((2, 1), "ADD_INV")
    z.rw((2,), "ADD_COMM")
    z.rw((2,), "ADD_ZERO")
    z.rw((), "ADD_COMM")
    z.rw((), "ADD_INV")
    ch.rw(p, "ADD_ZERO", reverse=True)
    ch.rw(p, "ADD_COMM")
    ch.splice_reversed(p + (1,), z.steps)
    ch.rw(p, "ADD_ASSOC")
    ch.rw(p + (2,), "ADD_INV")
    ch.rw(p, "ADD_ZERO")


def _m_neg_neg(ch: _Chain, p: tuple) -> None:
    """-(-a) -> a (uses ADD_COMM)."""
    a = _sub(ch, p)[1][1]
    w = _Chain(a)
    w.rw((), "ADD_ZERO", reverse=True)
    w.rw((2,), "ADD_INV", reverse=True, extra={"a": neg(a)})
    w.rw((), "ADD_ASSOC", reverse=True)
    w.rw((1,), "ADD_INV")
    w.rw((), "ADD_COMM")
    w.rw((), "ADD_ZERO")
    ch.splice_reversed(p, w.steps)


# Ring normaliser used for the long proof (P3). At every sum it produces a right-nested sum
# of signed monomials (m or -m, m a product tree of variables put in a fixed order by
# MUL_COMM), sorted, with adjacent m + -m pairs cancelled. It never uses MUL_ASSOC, so it
# only joins two sides whose monomials have the same tree shape up to MUL_COMM.


def _mono_key(t: tuple) -> tuple:
    return (-_size(t), format_expr(t))


def _elem_key(t: tuple) -> tuple:
    return (_mono_key(t[1]), 1) if t[0] == "neg" else (_mono_key(t), 0)


def _norm(ch: _Chain, p: tuple) -> None:
    t = _sub(ch, p)
    kind = t[0]
    if kind in ("var", "zero", "one"):
        return
    if kind == "add":
        _norm(ch, p + (1,))
        _norm(ch, p + (2,))
        _flatten(ch, p)
        _sort_and_cancel(ch, p)
        return
    if kind == "neg":
        _norm(ch, p + (1,))
        _push_neg(ch, p)
        return
    _norm(ch, p + (1,))
    _norm(ch, p + (2,))
    _expand_mul(ch, p)


def _push_neg(ch: _Chain, p: tuple) -> None:
    inner = _sub(ch, p)[1]
    if inner[0] == "add":
        _m_neg_add(ch, p)
        _push_neg(ch, p + (1,))
        _push_neg(ch, p + (2,))
    elif inner[0] == "neg":
        _m_neg_neg(ch, p)


def _expand_mul(ch: _Chain, p: tuple) -> None:
    t = _sub(ch, p)
    left, right = t[1], t[2]
    if right[0] == "add":
        ch.rw(p, "DISTRIB")
        _expand_mul(ch, p + (1,))
        _expand_mul(ch, p + (2,))
    elif left[0] == "add":
        ch.rw(p, "MUL_COMM")
        _expand_mul(ch, p)
    elif right[0] == "one":
        ch.rw(p, "MUL_ONE")
    elif left[0] == "one":
        ch.rw(p, "MUL_COMM")
        ch.rw(p, "MUL_ONE")
    elif right[0] == "neg":
        _m_neg_mul_right(ch, p, comm=True)
        _expand_mul(ch, p + (1,))
        _push_neg(ch, p)
    elif left[0] == "neg":
        ch.rw(p, "MUL_COMM")
        _expand_mul(ch, p)
    else:
        require(left[0] != "zero" and right[0] != "zero", "normaliser: products with 0 are not handled")


def _canon_mono(ch: _Chain, p: tuple) -> None:
    t = _sub(ch, p)
    if t[0] != "mul":
        return
    _canon_mono(ch, p + (1,))
    _canon_mono(ch, p + (2,))
    t = _sub(ch, p)
    if _mono_key(t[1]) > _mono_key(t[2]):
        ch.rw(p, "MUL_COMM")


def _sum_paths(t: tuple, base: tuple = ()) -> list[tuple]:
    """Element paths of a right-nested sum located at base."""
    paths = []
    p = base
    while t[0] == "add":
        paths.append(p + (1,))
        p = p + (2,)
        t = t[2]
    paths.append(p)
    return paths


def _flatten(ch: _Chain, base: tuple = ()) -> None:
    p = base
    while _sub(ch, p)[0] == "add":
        while _sub(ch, p + (1,))[0] == "add":
            ch.rw(p, "ADD_ASSOC")
        p = p + (2,)


def _sort_and_cancel(ch: _Chain, base: tuple = ()) -> None:
    for ep in _sum_paths(_sub(ch, base), base):
        e = _sub(ch, ep)
        _canon_mono(ch, ep + (1,) if e[0] == "neg" else ep)
    while True:
        changed = False
        paths = _sum_paths(_sub(ch, base), base)
        n = len(paths)
        for i in range(n - 1):
            q = paths[i][:-1]
            a, b = _sub(ch, paths[i]), _sub(ch, paths[i + 1])
            if _elem_key(a) > _elem_key(b):
                if i + 1 == n - 1:
                    ch.rw(q, "ADD_COMM")
                else:
                    ch.rw(q, "ADD_ASSOC", reverse=True)
                    ch.rw(q + (1,), "ADD_COMM")
                    ch.rw(q, "ADD_ASSOC")
                changed = True
        if not changed:
            break
    while True:
        t = _sub(ch, base)
        paths = _sum_paths(t, base)
        n = len(paths)
        hit = None
        for i in range(n - 1):
            a, b = _sub(ch, paths[i]), _sub(ch, paths[i + 1])
            if b[0] == "neg" and b[1] == a:
                hit = i
                break
        if hit is None:
            return
        require(n > 2, "normaliser: a sum cancelled to 0")
        q = paths[hit][:-1]
        if hit + 1 < n - 1:
            ch.rw(q, "ADD_ASSOC", reverse=True)
            ch.rw(q + (1,), "ADD_INV")
            _m_zero_left_comm(ch, q)
        else:
            ch.rw(q, "ADD_INV")
            ch.rw(q[:-1], "ADD_ZERO")


def _normal_form_chain(t: tuple) -> _Chain:
    ch = _Chain(t)
    _norm(ch, ())
    _flatten(ch)
    _sort_and_cancel(ch)
    return ch


def ring_identity_proof(name: str, lhs: tuple, rhs: tuple) -> dict:
    """A proof of lhs = rhs: lhs to its normal form, then the normal form back to rhs."""
    left = _normal_form_chain(lhs)
    right = _normal_form_chain(rhs)
    require(left.term == right.term, f"{name}: normal forms differ, the identity is not proved")
    steps = left.steps + [(after, before, label) for before, after, label in reversed(right.steps)]
    return _proof_from_steps(name, lhs, rhs, steps)


def _proof_from_steps(name: str, lhs: tuple, rhs: tuple, steps: list[tuple[tuple, tuple, str]]) -> dict:
    return {
        "name": name,
        "goal_lhs": format_expr(lhs),
        "goal_rhs": format_expr(rhs),
        "steps": [{"lhs": format_expr(a), "rhs": format_expr(b), "axiom": label} for a, b, label in steps],
    }



# --------------------------------------------------------------------------------------
# Notation used to write goals (it is expanded into the term language before checking)
# --------------------------------------------------------------------------------------

NOTATION = (
    "Goals are also given in a notation that is expanded into the term language before any "
    "check: a numeral n >= 2 is 1 + 1 + ... + 1 with n ones grouped to the left, e^2 is "
    "e*e, and a binary a - b is a + -b; '-' and '+' group to the left at the same level."
)


class _NotationParser(_Parser):
    def expr(self) -> tuple:
        t = self.prod()
        while self.peek() in ("+", "-"):
            op = self.take()
            r = self.prod()
            t = add(t, r) if op == "+" else add(t, neg(r))
        return t

    def unary(self) -> tuple:
        if self.peek() == "-":
            self.take()
            self.enter()
            t = neg(self.unary())
            self.nesting -= 1
            return t
        t = self.atom()
        if self.peek() == "^":
            self.take()
            if self.take() != "2":
                raise ExprError("only the exponent 2 is supported")
            t = mul(t, t)
        return t

    def atom(self) -> tuple:
        tok = self.peek()
        if tok is not None and tok.isdigit():
            self.take()
            k = int(tok)
            if k == 0:
                return ZERO
            t = ONE
            for _ in range(k - 1):
                t = add(t, ONE)
            return t
        return super().atom()


def _notation_tokens(text: str) -> list[str]:
    if not isinstance(text, str):
        raise ExprError("notation must be a string")
    out = _TOKEN_RE.findall(text)
    for tok in out:
        if not (tok[0] in _NAME_CHARS or tok in ("+", "*", "-", "(", ")", "^")):
            raise ExprError(f"character {tok!r} is not part of the notation")
    return out


def parse_notation(text: str) -> tuple:
    """Expand an expression written in NOTATION into a term of the term language."""
    p = _NotationParser(_notation_tokens(text))
    t = p.expr()
    if p.pos != len(p.toks):
        raise ExprError(f"unexpected token {p.toks[p.pos]!r}")
    return t


# --------------------------------------------------------------------------------------
# Compact step format used in the certificate
# --------------------------------------------------------------------------------------

STEP_FORMAT = (
    "Each certificate step is {axiom, at, old, new}: 'at' is a path of child indices from the "
    "root of the current term, written with dots ('' is the root; 1 = left operand or the "
    "operand of unary -, 2 = right operand), "
    "'old' is the subterm found there and 'new' replaces it. The first current term is goal_lhs; "
    "after the last step the current term must equal goal_rhs. The step is valid when (old, new) "
    "is one instance of the axiom read in either direction (REFL: old = new)."
)


def _rewrite_path(lhs: tuple, rhs: tuple, label: str) -> tuple:
    """A position at which rhs is lhs with one instance of label replaced; for any other pair
    the position where the two terms first diverge."""
    if label != REFL and lhs == rhs:
        stack = [()]
        while stack:
            p = stack.pop(0)
            s = _at(lhs, p)
            if _is_instance(label, s, s):
                return p
            if s[0] not in ("var", "zero", "one"):
                stack.extend(p + (i,) for i in range(1, len(s)))
    p: tuple = ()
    l, r = lhs, rhs
    while True:
        if label in AXIOM_SCHEMAS and _is_instance(label, l, r):
            return p
        if l[0] != r[0] or l[0] in ("var", "zero", "one"):
            return p
        differing = [i for i in range(1, len(l)) if l[i] != r[i]]
        if len(differing) != 1:
            return p
        p = p + (differing[0],)
        l, r = l[differing[0]], r[differing[0]]


def _path_text(p: tuple) -> str:
    return ".".join(str(i) for i in p)


def _path_from_text(text: str) -> tuple:
    return tuple(int(x) for x in text.split(".")) if text else ()


def compact_steps(term: dict) -> list[dict]:
    """The steps of a full-string proof term in STEP_FORMAT."""
    out = []
    cache: dict[str, tuple] = {}

    def parsed(text: str) -> tuple:
        if text not in cache:
            cache[text] = parse_expr(text)
        return cache[text]

    for st in term["steps"]:
        lhs, rhs = parsed(st["lhs"]), parsed(st["rhs"])
        p = _rewrite_path(lhs, rhs, st["axiom"])
        out.append({"axiom": st["axiom"], "at": _path_text(p), "old": format_expr(_at(lhs, p)), "new": format_expr(_at(rhs, p))})
    return out


def _replay_compact(goal_lhs: str, steps: list[dict]) -> tuple:
    cur = parse_expr(goal_lhs)
    for st in steps:
        p = _path_from_text(st["at"])
        require(_at(cur, p) == parse_expr(st["old"]), "compact step: old subterm not found")
        cur = _put(cur, p, parse_expr(st["new"]))
    return cur


# --------------------------------------------------------------------------------------
# More named structures, shipped proofs and controls
# --------------------------------------------------------------------------------------


def _f2_cubed_nonassoc() -> dict:
    # F2^3 with basis 1, e, f (element = bitmask: bit0 -> 1, bit1 -> e, bit2 -> f);
    # products e*e = f, f*f = e, e*f = f*e = 0, 1 is the unit; bilinear and commutative.
    basis_prod = {(0, 0): 1, (0, 1): 2, (1, 0): 2, (0, 2): 4, (2, 0): 4, (1, 1): 4, (2, 2): 2, (1, 2): 0, (2, 1): 0}

    def m(x: int, y: int) -> int:
        acc = 0
        for i in range(3):
            for j in range(3):
                if (x >> i) & 1 and (y >> j) & 1:
                    acc ^= basis_prod[(i, j)]
        return acc

    return {
        "size": 8,
        "zero": 0,
        "one": 1,
        "neg": list(range(8)),
        "add": [[x ^ y for y in range(8)] for x in range(8)],
        "mul": [[m(x, y) for y in range(8)] for x in range(8)],
    }


def _named_structures() -> list[tuple[str, str, dict]]:
    """The named structures searched after all 2-element structures: (id, description, tables)."""
    return [
        ("Z7_mul_2xy", "Z/7 with x*y := 2xy (other operations as in the ring Z/7)", _modular(7, mul_fn=lambda x, y: 2 * x * y)),
        ("Z7_neg_x_plus_1", "Z/7 with -x := x + 1 (other operations as in the ring Z/7)", _modular(7, neg_fn=lambda x: x + 1)),
        ("Z7_zero_is_3", "Z/7 with the constant 0 interpreted as 3 and -x := 3 - x (other operations as in the ring Z/7)", _modular(7, zero=3, neg_fn=lambda x: 3 - x)),
        (
            "Z5_mul_nonbilinear",
            "Z/5 with x*y := xy + (x^2 - x)(y^2 - y) (other operations as in the ring Z/5)",
            _modular(5, mul_fn=lambda x, y: x * y + (x * x - x) * (y * y - y)),
        ),
        (
            "C3_nonassoc_add",
            "3 elements; + is commutative with identity 0 and not associative; tables as given",
            {"size": 3, "zero": 0, "one": 0, "neg": [0, 2, 2], "add": [[0, 1, 2], [1, 0, 0], [2, 0, 0]], "mul": [[0, 0, 0], [0, 1, 1], [0, 1, 1]]},
        ),
        ("UT2_Z3", "upper-triangular 2x2 matrices over Z/3 (a ring with 1; multiplication not commutative)", _upper_triangular_z3()),
        ("S3_zero_product", "permutations of 3 points, + is composition, every product is the identity permutation", _s3_zero_product()),
        ("F2_cubed_nonassoc", "F2^3 with basis 1, e, f and e*e = f, f*f = e, e*f = f*e = 0 (commutative, 1 is a unit, not associative)", _f2_cubed_nonassoc()),
    ]


MODEL_SEARCH_SPACE = (
    "all 4096 structures on the carrier {0, 1} (every choice of the tables for +, * and - "
    "and of the elements interpreting 0 and 1, in a fixed order), then the named structures "
    "Z7_mul_2xy, Z7_neg_x_plus_1, Z7_zero_is_3, Z5_mul_nonbilinear, C3_nonassoc_add, UT2_Z3, "
    "S3_zero_product"
    " and F2_cubed_nonassoc, in that order"
)

P1_NAME = "P1_SquareBinomial"
P2_NAME = "P2_DiffSquares"
P3_NAME = "P3_SchurIdentity"
TIGHT_CONTROL_NAME = "P4_TightControl_Null"
TIGHT_CONTROL_AMBIENT = ["ADD_ZERO", "ADD_COMM"]
TIGHT_CONTROL_PLANTED_AXIOM = "MUL_COMM"

P3_NOTATION_LHS = "2*(a*x^2 + 2*y^2 + 3*z^2 - 2*x*y - 4*y*z - 2*x*z)"
P3_NOTATION_RHS = "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z - 2*x)^2"


def _chain_term(name: str, ch: _Chain, start: tuple) -> dict:
    return _proof_from_steps(name, start, ch.term, ch.steps)


def _p1() -> dict:
    start = parse_expr("(x + y)*(x + y)")
    ch = _Chain(start)
    ch.rw((), "DISTRIB")
    ch.rw((1,), "MUL_COMM")
    ch.rw((1,), "DISTRIB")
    ch.rw((2,), "MUL_COMM")
    ch.rw((2,), "DISTRIB")
    ch.rw((2, 1), "MUL_COMM")
    ch.rw((), "ADD_ASSOC", reverse=True)
    ch.rw((1,), "ADD_ASSOC")
    require(ch.term == parse_expr("x*x + (x*y + x*y) + y*y"), "P1 builder ended elsewhere")
    return _chain_term(P1_NAME, ch, start)


def _p2() -> dict:
    # Without ADD_COMM: a*0 = 0, the left inverse and the left zero are derived inline.
    start = parse_expr("(x + -y)*(x + y)")
    ch = _Chain(start)
    ch.rw((), "MUL_COMM")  # (x + y)*(x + -y)
    ch.rw((), "DISTRIB")  # (x + y)*x + (x + y)*(-y)
    ch.rw((1,), "MUL_COMM")
    ch.rw((1,), "DISTRIB")  # (x*x + x*y) + ...
    ch.rw((2,), "MUL_COMM")
    ch.rw((2,), "DISTRIB")  # ... + (-y*x + -y*y)
    require(ch.term == parse_expr("(x*x + x*y) + (-y*x + -y*y)"), "P2 builder: unexpected expansion")
    ch.rw((), "ADD_ASSOC")  # x*x + (x*y + (-y*x + -y*y))
    ch.rw((2,), "ADD_ASSOC", reverse=True)  # x*x + ((x*y + -y*x) + -y*y)
    ch.rw((2, 1, 2), "MUL_COMM")  # x*y + x*(-y)
    ch.rw((2, 1), "DISTRIB", reverse=True)  # x*(y + -y)
    ch.rw((2, 1, 2), "ADD_INV")  # x*0
    _m_mul_zero(ch, (2, 1))  # 0
    ch.rw((2, 2), "MUL_COMM")  # y*(-y)
    _m_neg_mul_right(ch, (2, 2), comm=False)  # -(y*y)
    _m_zero_left(ch, (2,))  # x*x + -(y*y)
    require(ch.term == parse_expr("x*x + -(y*y)"), "P2 builder ended elsewhere")
    return _chain_term(P2_NAME, ch, start)


def _p3() -> dict:
    return ring_identity_proof(P3_NAME, parse_notation(P3_NOTATION_LHS), parse_notation(P3_NOTATION_RHS))


def _p4() -> dict:
    start = parse_expr("a + (b + 0)")
    ch = _Chain(start)
    ch.rw((2,), "ADD_ZERO")
    ch.rw((), "ADD_COMM")
    return _chain_term(TIGHT_CONTROL_NAME, ch, start)


# DI-1 proofs: three proofs of 0 + a = a.


def _zero_add_short() -> dict:
    start = parse_expr("0 + a")
    ch = _Chain(start)
    _m_zero_left_comm(ch, ())
    return _chain_term("zero_add_by_ADD_COMM", ch, start)


def _zero_add_group() -> dict:
    start = parse_expr("0 + a")
    ch = _Chain(start)
    _m_zero_left(ch, ())
    return _chain_term("zero_add_without_ADD_COMM", ch, start)


def _zero_add_group_detour() -> dict:
    start = parse_expr("0 + a")
    ch = _Chain(start)
    ch.rw((), "ADD_ZERO", reverse=True)
    ch.rw((), "ADD_ZERO")
    _m_zero_left(ch, ())
    return _chain_term("zero_add_without_ADD_COMM_with_detour", ch, start)


def _p1_relabelled(label: str) -> dict:
    t = _p1()
    t["steps"] = [dict(st, axiom=label) for st in t["steps"]]
    return t


def _p1_merged() -> dict:
    t = _p1()
    first, second = t["steps"][0], t["steps"][1]
    t["steps"] = [{"lhs": first["lhs"], "rhs": second["rhs"], "axiom": "DISTRIB"}] + t["steps"][2:]
    return t


def negative_controls() -> list[dict]:
    """Proof terms the checker must reject, with the ambient list and the reason expected."""
    one_step = lambda lhs, rhs, label: {"goal_lhs": lhs, "goal_rhs": rhs, "steps": [{"lhs": lhs, "rhs": rhs, "axiom": label}]}  # noqa: E731
    return [
        {"name": "zero_eq_one_by_ADD_COMM", "ambient": list(ALL_AXIOMS), "term": one_step("0", "1", "ADD_COMM"), "reason": "STEP_0_NOT_ONE_INSTANCE_OF:ADD_COMM"},
        {"name": "zero_eq_one_by_REFL", "ambient": [], "term": one_step("0", "1", REFL), "reason": "REFL_SIDES_DIFFER_AT_0"},
        {"name": "P1_every_label_MUL_ONE", "ambient": list(ALL_AXIOMS), "term": _p1_relabelled("MUL_ONE"), "reason": "STEP_0_NOT_ONE_INSTANCE_OF:MUL_ONE"},
        {"name": "P1_first_two_steps_merged", "ambient": list(ALL_AXIOMS), "term": _p1_merged(), "reason": "STEP_0_NOT_ONE_INSTANCE_OF:DISTRIB"},
        {"name": "P4_without_ADD_ZERO_in_ambient", "ambient": ["ADD_COMM"], "term": _p4(), "reason": "MISSING_AXIOM:ADD_ZERO"},
    ]


def shipped_proof_terms() -> list[tuple[dict, list[str]]]:
    """(proof term, ambient list) for P1-P4."""
    return [
        (_p1(), list(ALL_AXIOMS)),
        (_p2(), list(ALL_AXIOMS)),
        (_p3(), list(ALL_AXIOMS)),
        (_p4(), list(TIGHT_CONTROL_AMBIENT)),
    ]


# --------------------------------------------------------------------------------------
# DI-1
# --------------------------------------------------------------------------------------

DI1_RULE = (
    "VergeCore.DI1Admitted baseTotal efTotal baseUsed efUsed := efTotal < baseTotal AND "
    "efUsed is contained in baseUsed. Here total = number of proof steps and used = footprint "
    "of the checked proof; delta_k = base size - candidate size."
)

DI1_VERDICTS = (
    "ADMITTED",
    "REJECTED_AXIOM_INFLATION",
    "REJECTED_NOT_SMALLER",
    "REJECTED_AXIOM_INFLATION_AND_NOT_SMALLER",
)


def di1_decide(base_size: int, candidate_size: int, base_footprint: list[str], candidate_footprint: list[str]) -> dict:
    """The DI1Admitted rule on given sizes and footprints."""
    for v in (base_size, candidate_size):
        if not isinstance(v, int) or isinstance(v, bool) or v < 0:
            raise ValueError(f"size must be a non-negative int, got {v!r}")
    for fp in (base_footprint, candidate_footprint):
        problem = _ambient_problem(fp)
        if problem is not None:
            raise ValueError(f"footprint is not a list of distinct known labels: {problem}")
    inflated = sorted(set(candidate_footprint) - set(base_footprint))
    smaller = candidate_size < base_size
    if smaller and not inflated:
        verdict = "ADMITTED"
    elif smaller:
        verdict = "REJECTED_AXIOM_INFLATION"
    elif not inflated:
        verdict = "REJECTED_NOT_SMALLER"
    else:
        verdict = "REJECTED_AXIOM_INFLATION_AND_NOT_SMALLER"
    return {
        "base_size": base_size,
        "candidate_size": candidate_size,
        "delta_k": base_size - candidate_size,
        "base_footprint": sorted(base_footprint),
        "candidate_footprint": sorted(candidate_footprint),
        "inflated_axioms": inflated,
        "admitted": verdict == "ADMITTED",
        "verdict": verdict,
    }


def di1_compare(ambient_axioms: object, base_term: object, candidate_term: object) -> dict:
    """Check two proofs of the same goal and apply di1_decide to their step counts and footprints."""
    ok_b, why_b, info_b = _check(ambient_axioms, base_term)
    ok_c, why_c, info_c = _check(ambient_axioms, candidate_term)
    if not ok_b or info_b is None:
        raise ValueError(f"base proof rejected: {why_b}")
    if not ok_c or info_c is None:
        raise ValueError(f"candidate proof rejected: {why_c}")
    if info_b["goal"] != info_c["goal"]:
        raise ValueError("base and candidate prove different goals")
    return di1_decide(info_b["step_count"], info_c["step_count"], info_b["footprint"], info_c["footprint"])


def di1_cases() -> list[dict]:
    """The DI-1 cases: two proofs of 0 + a = a each, and the verdict the case is built to get."""
    return [
        {"case": "clean_compression", "base": _zero_add_group_detour(), "candidate": _zero_add_group(), "expected_verdict": "ADMITTED"},
        {"case": "planted_inflation", "base": _zero_add_group(), "candidate": _zero_add_short(), "expected_verdict": "REJECTED_AXIOM_INFLATION"},
        {"case": "same_proof_not_smaller", "base": _zero_add_group(), "candidate": _zero_add_group(), "expected_verdict": "REJECTED_NOT_SMALLER"},
        {"case": "planted_inflation_not_smaller", "base": _zero_add_short(), "candidate": _zero_add_group(), "expected_verdict": "REJECTED_AXIOM_INFLATION_AND_NOT_SMALLER"},
    ]


# --------------------------------------------------------------------------------------
# Footprint evidence and the certificate
# --------------------------------------------------------------------------------------

CROSS_CHECK_MAX_ASSIGNMENTS = 5000


def _proof_record(term: dict) -> dict:
    return {"goal_lhs": term["goal_lhs"], "goal_rhs": term["goal_rhs"], "steps": compact_steps(term), "step_count": len(term["steps"])}


def _use_model(models: dict, mid: str, desc: str, model: dict) -> None:
    if mid not in models:
        validate_model(model)
        models[mid] = dict(model, description=desc)


def footprint_evidence(term: dict, ambient: list[str], search: ModelSearch, models: dict) -> dict:
    """Footprint, pruned labels, and the necessity / independence evidence for one proof term."""
    rep = extract_footprint(ambient, term)
    goal = (parse_expr(term["goal_lhs"]), parse_expr(term["goal_rhs"]))
    necessity = []
    for label in rep["footprint"]:
        others = [f for f in rep["footprint"] if f != label]
        found = search.find(others, goal)
        if found is None:
            necessity.append({"axiom": label, "status": "NOT_SHOWN"})
            continue
        mid, desc, model, env = found
        _use_model(models, mid, desc, model)
        require(_fails_at(model, goal, env), "necessity witness does not falsify the goal")
        necessity.append({"axiom": label, "status": "SHOWN", "model": mid, "goal_fails_at": env})
    independence = []
    for label in rep["pruned_axioms"]:
        found = search.find(rep["footprint"], _SCHEMA_TERMS[label])
        if found is None:
            independence.append({"axiom": label, "status": "NOT_SHOWN"})
            continue
        mid, desc, model, env = found
        _use_model(models, mid, desc, model)
        independence.append({"axiom": label, "status": "SHOWN", "model": mid, "axiom_fails_at": env})
    rep.update(_proof_record(term))
    rep["necessity"] = necessity
    rep["independence"] = independence
    return rep


def soundness_cross_check(proofs: list[tuple[str, dict, list[str]]], models: dict) -> dict:
    """
    For every (proof, structure) pair in which all footprint labels of the proof hold, the
    goal must hold for every assignment (checked when size^variables <= CROSS_CHECK_MAX_ASSIGNMENTS).
    A failure would mean the checker accepted a proof that is not sound.
    """
    checked = skipped = 0
    for name, term, footprint in proofs:
        goal = (parse_expr(term["goal_lhs"]), parse_expr(term["goal_rhs"]))
        nvars = len(_variables_of_equation(goal))
        for mid in sorted(models):
            model = models[mid]
            if not all(axiom_holds(model, label) for label in footprint):
                continue
            if model["size"] ** nvars > CROSS_CHECK_MAX_ASSIGNMENTS:
                skipped += 1
                continue
            require(first_failure(model, goal) is None, f"{name}: goal fails in {mid} although its footprint holds")
            checked += 1
    return {"pairs_checked": checked, "pairs_skipped_too_many_assignments": skipped, "max_assignments": CROSS_CHECK_MAX_ASSIGNMENTS}


def build_suite_c() -> dict:
    search = ModelSearch()
    models: dict = {}

    reports = []
    all_proofs: list[tuple[str, dict, list[str]]] = []
    for term, ambient in shipped_proof_terms():
        rep = footprint_evidence(term, ambient, search, models)
        if term["name"] == P3_NAME:
            rep["notation"] = f"{P3_NOTATION_LHS} = {P3_NOTATION_RHS}"
        reports.append(rep)
        all_proofs.append((term["name"], term, rep["footprint"]))
        require(_replay_compact(term["goal_lhs"], rep["steps"]) == parse_expr(term["goal_rhs"]), "compact steps do not replay")
    by_name = {r["name"]: r for r in reports}

    # Tight control: every ambient label shown necessary, nothing pruned; planted variant
    # with one extra ambient label must prune exactly that label.
    tight = by_name[TIGHT_CONTROL_NAME]
    tight_all_necessary = all(e["status"] == "SHOWN" for e in tight["necessity"]) and tight["footprint"] == sorted(TIGHT_CONTROL_AMBIENT)
    require(tight_all_necessary, "tight control: an ambient label is not shown necessary")
    require(tight["pruned_axioms"] == [], "tight control pruned a label")
    planted_ambient = list(TIGHT_CONTROL_AMBIENT) + [TIGHT_CONTROL_PLANTED_AXIOM]
    planted = footprint_evidence(_p4(), planted_ambient, search, models)
    require(planted["pruned_axioms"] == [TIGHT_CONTROL_PLANTED_AXIOM], "planted tight control did not prune exactly the planted label")
    tight_control = {
        "term": TIGHT_CONTROL_NAME,
        "ambient_axioms": tight["ambient_axioms"],
        "pruned_axioms": tight["pruned_axioms"],
        "ambient_shown_necessary": sum(1 for e in tight["necessity"] if e["status"] == "SHOWN"),
        "planted_variant": {
            "ambient_axioms": planted["ambient_axioms"],
            "planted_axiom": TIGHT_CONTROL_PLANTED_AXIOM,
            "pruned_axioms": planted["pruned_axioms"],
            "independence": planted["independence"],
        },
    }

    # Negative controls.
    negatives = []
    for nc in negative_controls():
        ok, reason = check_proof_term(nc["ambient"], nc["term"])
        require(not ok and reason == nc["reason"], f"negative control {nc['name']}: got {ok}, {reason}")
        negatives.append(
            {
                "name": nc["name"],
                "ambient_axioms": nc["ambient"],
                "goal_lhs": nc["term"]["goal_lhs"],
                "goal_rhs": nc["term"]["goal_rhs"],
                "steps": compact_steps(nc["term"]),
                "rejected_with": reason,
            }
        )

    # DI-1.
    di1_results = []
    for case in di1_cases():
        res = di1_compare(ALL_AXIOMS, case["base"], case["candidate"])
        require(res["verdict"] == case["expected_verdict"], f"DI-1 case {case['case']}: {res['verdict']}")
        all_proofs.append((case["base"]["name"], case["base"], res["base_footprint"]))
        all_proofs.append((case["candidate"]["name"], case["candidate"], res["candidate_footprint"]))
        di1_results.append(
            dict(
                res,
                case=case["case"],
                expected_verdict=case["expected_verdict"],
                base=dict(_proof_record(case["base"]), name=case["base"]["name"]),
                candidate=dict(_proof_record(case["candidate"]), name=case["candidate"]["name"]),
            )
        )
    inflating = [r for r in di1_results if r["inflated_axioms"]]
    di1 = {
        "rule": DI1_RULE,
        "size_measure": "number of proof steps",
        "ambient_axioms": list(ALL_AXIOMS),
        "cases": di1_results,
        "inflating_candidates": len(inflating),
        "inflating_candidates_rejected": sum(1 for r in inflating if not r["admitted"]),
        "admitted": sum(1 for r in di1_results if r["admitted"]),
    }

    cross = soundness_cross_check(all_proofs, models)

    summary = {
        "proof_terms": len(reports),
        "proof_steps_checked": sum(r["step_count"] for r in reports),
        "retained_axioms": sum(len(r["footprint"]) for r in reports),
        "retained_shown_necessary": sum(1 for r in reports for e in r["necessity"] if e["status"] == "SHOWN"),
        "retained_necessity_not_shown": sum(1 for r in reports for e in r["necessity"] if e["status"] == "NOT_SHOWN"),
        "pruned_axioms": sum(len(r["pruned_axioms"]) for r in reports),
        "pruned_shown_independent": sum(1 for r in reports for e in r["independence"] if e["status"] == "SHOWN"),
        "pruned_independence_not_shown": sum(1 for r in reports for e in r["independence"] if e["status"] == "NOT_SHOWN"),
        "negative_controls_rejected": len(negatives),
    }

    return {
        "suite": "Suite_C_M9_Equational_Footprints_DI1",
        "term_grammar": TERM_GRAMMAR,
        "notation": NOTATION,
        "step_rule": STEP_RULE,
        "step_format": STEP_FORMAT,
        "axiom_schemas": dict(AXIOM_SCHEMAS),
        "model_search_space": MODEL_SEARCH_SPACE,
        "models": {mid: models[mid] for mid in sorted(models)},
        "proof_terms": reports,
        "tight_control": tight_control,
        "negative_controls": negatives,
        "di1_axiom_inflation_guard": di1,
        "soundness_cross_check": cross,
        "summary": summary,
    }
