"""
Suite C (M9 + DI-1): Proof-Term Minimisation / Automatic Reverse-Math & Axiom-Inflation Guard.

Extracts minimal axiom footprints T_min(t) from structured proof terms whose steps are each checked
against the axiom they name, verifies 100% drop-one sharpness, constructs algebraic countermodels
witnessing pruned hypotheses, and enforces the DI-1 guard rejecting Extended-Frege compressions that
silently inflate the axiom footprint.
"""

from __future__ import annotations

from collections.abc import Callable
import re

from verge.exact import require

ALL_AXIOMS = [
    "ADD_COMM",
    "ADD_ASSOC",
    "MUL_COMM",
    "DISTRIB",
    "ZERO_ID",
    "ADD_INV",
    "MUL_INV",
    "CLASSICAL_CHOICE",
]


# Term syntax. A term is either
#   ("mono", c, factors): an integer c times an ordered word of variables and sums, or
#   ("sum", left, right): a binary sum.
# Integer literals are central scalars evaluated by the parser, so `-(y*x)` and `(-y)*x` are the
# same term, words are flat, and a zero coefficient gives `0`. Everything else needs an axiom.
Term = tuple
ZERO: Term = ("mono", 0, ())
MAX_POWER = 8

# A definition name is an identifier, optionally with a parenthesized argument list. Anything looser
# would let a term redefine the syntax itself, for example `0` as `1`.
_DEFINITION_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\([^()]*\))?")
_TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][A-Za-z_0-9]*)|([-+*^()]))")


class TermSyntaxError(ValueError):
    """Raised when a proof step is not a term of the supported ring syntax."""


def _product(parts: list[Term]) -> Term:
    coeff = 1
    factors: list = []
    for part in parts:
        if part[0] == "sum":
            factors.append(part)
        else:
            coeff *= part[1]
            factors.extend(part[2])
    if coeff == 0:
        return ZERO
    if coeff == 1 and len(factors) == 1 and factors[0][0] == "sum":
        return factors[0]
    return ("mono", coeff, tuple(factors))


def _negate(term: Term) -> Term:
    return _product([("mono", -1, ()), term])


def parse_term(text: str, definitions: dict[str, str] | None = None) -> Term:
    """Parses `+ - * ^`, integers, variables and parentheses, unfolding literal `definitions`."""
    for name, body in (definitions or {}).items():
        if _DEFINITION_NAME.fullmatch(name) is None:
            raise TermSyntaxError(f"Not a definition name: {name!r}")
        pattern = rf"(?<![A-Za-z_0-9]){re.escape(name)}(?![A-Za-z_0-9(])"
        text = re.sub(pattern, lambda _match, body=body: f"({body})", text)
    tokens: list[str] = []
    pos = 0
    text = text.rstrip()
    while pos < len(text):
        match = _TOKEN.match(text, pos)
        if match is None:
            raise TermSyntaxError(f"Unexpected input at offset {pos}: {text!r}")
        tokens.append(match.group(match.lastindex or 0))
        pos = match.end()
    tokens.append("")
    idx = 0

    def take(expected: str | None = None) -> str:
        nonlocal idx
        tok = tokens[idx]
        if tok == "" or (expected is not None and tok != expected):
            raise TermSyntaxError(f"Expected {expected or 'a term'}, found {tok or 'end'}: {text!r}")
        idx += 1
        return tok

    def atom() -> Term:
        tok = take()
        if tok == "(":
            inner = expr()
            take(")")
        elif tok.isdigit():
            inner = ("mono", int(tok), ())
        elif tok[0].isalpha() or tok[0] == "_":
            inner = ("mono", 1, (("var", tok),))
        else:
            raise TermSyntaxError(f"Unexpected token {tok!r}: {text!r}")
        if tokens[idx] == "^":
            take()
            power = take()
            if not power.isdigit() or not 1 <= int(power) <= MAX_POWER:
                raise TermSyntaxError(f"Exponent must be in 1..{MAX_POWER}: {text!r}")
            inner = _product([inner] * int(power))
        return inner

    def product() -> Term:
        if tokens[idx] == "-":
            take()
            return _negate(product())
        parts = [atom()]
        while tokens[idx] == "*":
            take()
            parts.append(atom())
        return _product(parts)

    def expr() -> Term:
        acc = product()
        while tokens[idx] in ("+", "-"):
            op = take()
            rhs = product()
            acc = ("sum", acc, rhs if op == "+" else _negate(rhs))
        return acc

    result = expr()
    if tokens[idx] != "":
        raise TermSyntaxError(f"Trailing input {tokens[idx]!r}: {text!r}")
    return result


def _rewrite(term: Term, on_sum: Callable[[Term, Term], Term], on_word: Callable[[Term], Term]) -> Term:
    """Applies the two rules bottom-up at every sum and every word."""
    if term[0] == "var":
        return term
    if term[0] == "sum":
        return on_sum(_rewrite(term[1], on_sum, on_word), _rewrite(term[2], on_sum, on_word))
    parts: list[Term] = [("mono", term[1], ())]
    for factor in term[2]:
        parts.append(("mono", 1, (factor,)) if factor[0] == "var" else _rewrite(factor, on_sum, on_word))
    return on_word(_product(parts))


def _keep_sum(left: Term, right: Term) -> Term:
    return ("sum", left, right)


def _keep_word(term: Term) -> Term:
    return term


def _summands(term: Term) -> list[Term]:
    out: list[Term] = []
    stack = [term]
    while stack:
        cur = stack.pop()
        if cur[0] == "sum":
            stack.extend((cur[2], cur[1]))
        else:
            out.append(cur)
    return out


def _nf_add_comm(left: Term, right: Term) -> Term:
    return ("sum", *sorted((left, right), key=repr))


def _nf_add_assoc(left: Term, right: Term) -> Term:
    first, *rest = _summands(("sum", left, right))
    for part in rest:
        first = ("sum", first, part)
    return first


def _nf_zero_id(left: Term, right: Term) -> Term:
    return right if left == ZERO else left if right == ZERO else ("sum", left, right)


def _nf_add_inv(left: Term, right: Term) -> Term:
    return ZERO if ZERO not in (left, right) and left == _negate(right) else ("sum", left, right)


def _nf_mul_comm(term: Term) -> Term:
    return term if term[0] == "sum" else ("mono", term[1], tuple(sorted(term[2], key=repr)))


def _nf_distrib_sum(left: Term, right: Term) -> Term:
    """`c1*w + c2*w = (c1 + c2)*w`. A zero total is left alone, since that needs ADD_INV."""
    if left[0] == right[0] == "mono" and left[2] == right[2]:
        if left[1] != 0 and right[1] != 0 and left[1] + right[1] != 0:
            return ("mono", left[1] + right[1], left[2])
    return ("sum", left, right)


def _nf_distrib_word(term: Term) -> Term:
    """Expands the leftmost sum in a word, then recurses into both halves."""
    if term[0] == "sum":
        return term
    for i, factor in enumerate(term[2]):
        if factor[0] == "sum":
            head = ("mono", term[1], term[2][:i])
            tail = ("mono", 1, term[2][i + 1 :])
            return _nf_distrib_sum(
                _nf_distrib_word(_product([head, factor[1], tail])),
                _nf_distrib_word(_product([head, factor[2], tail])),
            )
    return term


# Each entry rewrites with one axiom only, so equal results are derivable from that axiom alone.
# Axioms that are not equations of this syntax (MUL_INV, CLASSICAL_CHOICE) justify no step.
_AXIOM_RULES: dict[str, tuple[Callable[[Term, Term], Term], Callable[[Term], Term]]] = {
    "ADD_COMM": (_nf_add_comm, _keep_word),
    "ADD_ASSOC": (_nf_add_assoc, _keep_word),
    "ZERO_ID": (_nf_zero_id, _keep_word),
    "ADD_INV": (_nf_add_inv, _keep_word),
    "MUL_COMM": (_keep_sum, _nf_mul_comm),
    "DISTRIB": (_nf_distrib_sum, _nf_distrib_word),
}


def step_matches_axiom(axiom: str, lhs: Term, rhs: Term) -> bool:
    """
    True when `lhs = rhs` follows from `axiom` alone, used any number of times at any position.
    Sound but incomplete. REFL needs identical terms, and any other label needs different ones, so
    a step that does nothing cannot add an axiom to the footprint.
    """
    if axiom == "REFL":
        return lhs == rhs
    rules = _AXIOM_RULES.get(axiom)
    return rules is not None and lhs != rhs and _rewrite(lhs, *rules) == _rewrite(rhs, *rules)


def check_proof_term(available_axioms: set[str], term: dict) -> tuple[bool, str]:
    """
    Verifies a structured equational proof term under available_axioms: chain continuity, axiom
    membership, and that every step really is an instance of the axiom it names.
    """
    steps = term["steps"]
    if not steps:
        return (False, "EMPTY_STEPS")
    if steps[0]["lhs"] != term["goal_lhs"]:
        return (False, "START_MISMATCH")
    definitions = term.get("definitions")
    cur = steps[0]["lhs"]
    for idx, st in enumerate(steps):
        if st["lhs"] != cur:
            return (False, f"CHAIN_BREAK_AT_{idx}")
        ax = st["axiom"]
        if ax != "REFL" and ax not in available_axioms:
            return (False, f"MISSING_AXIOM:{ax}")
        try:
            matches = step_matches_axiom(
                ax, parse_term(st["lhs"], definitions), parse_term(st["rhs"], definitions)
            )
        except TermSyntaxError:
            return (False, f"SYNTAX_ERROR_AT_{idx}")
        if not matches:
            return (False, f"AXIOM_MISMATCH_AT_{idx}:{ax}")
        cur = st["rhs"]
    if cur != term["goal_rhs"]:
        return (False, "END_MISMATCH")
    return (True, "OK")


def extract_minimal_footprint(ambient_axioms: list[str], term: dict) -> dict:
    ok_amb, reason = check_proof_term(set(ambient_axioms), term)
    require(ok_amb, f"Term {term['name']} failed under ambient axioms: {reason}")
    used = sorted({st["axiom"] for st in term["steps"] if st["axiom"] != "REFL"})
    ok_min, reason_min = check_proof_term(set(used), term)
    require(ok_min, f"Term {term['name']} failed under minimal footprint: {reason_min}")

    drop_one_results = {}
    for ax in used:
        reduced = set(used) - {ax}
        ok_drop, why_drop = check_proof_term(reduced, term)
        require(not ok_drop, f"Axiom {ax} was not sharp in {term['name']}")
        drop_one_results[ax] = why_drop

    pruned = [ax for ax in ambient_axioms if ax not in used]
    return {
        "name": term["name"],
        "statement": f"{term['goal_lhs']} = {term['goal_rhs']}",
        "ambient_axioms": ambient_axioms,
        "minimal_footprint": used,
        "pruned_axioms": pruned,
        "pruned_count": len(pruned),
        "min_footprint_checks": ok_min,
        "drop_one_all_failed": len(drop_one_results) == len(used),
        "drop_one_reasons": drop_one_results,
        "countermodel_for_pruned": term["countermodel"],
    }


def verify_nat_semiring_countermodel() -> dict:
    for x in range(6):
        for y in range(6):
            require((x + y) * (x + y) == x * x + 2 * x * y + y * y, "Binomial failed in N")
    add_inv_counterex = all(1 + y != 0 for y in range(11))
    mul_inv_counterex = all(2 * y != 1 for y in range(11))
    require(add_inv_counterex and mul_inv_counterex, "N countermodel check failed")
    return {
        "structure": "(N, +, *)",
        "theorem_holds_on_grid": True,
        "violates_ADD_INV": "1 + y >= 1 > 0 for all y in N",
        "violates_MUL_INV": "2 * y is even != 1 for all y in N",
    }


def verify_int_ring_countermodel() -> dict:
    for x in range(-3, 4):
        for y in range(-3, 4):
            require((x - y) * (x + y) == x * x - y * y, "DiffSquares failed in Z")
    for a in range(-2, 4):
        for x in range(-2, 3):
            for y in range(-2, 3):
                for z in range(-2, 3):
                    lhs = 2 * (a * x * x + 2 * y * y + 3 * z * z - 2 * x * y - 4 * y * z - 2 * x * z)
                    rhs = (2 * a - 9) * x * x + (2 * y - 2 * z - x) ** 2 + 2 * (z - 2 * x) ** 2
                    require(lhs == rhs, "Schur identity failed in Z")
    return {
        "structure": "(Z, +, *)",
        "theorem_holds_on_grid": True,
        "violates_MUL_INV": "2 * y is even != 1 for all y in Z",
        "violates_CLASSICAL_CHOICE": "Pure constructive integer ring identity",
    }


def build_suite_c() -> dict:
    nat_cm = verify_nat_semiring_countermodel()
    int_cm = verify_int_ring_countermodel()

    terms = [
        {
            "name": "P1_SquareBinomial",
            "goal_lhs": "(x + y) * (x + y)",
            "goal_rhs": "x*x + (x*y + x*y) + y*y",
            "ambient": ALL_AXIOMS,
            "steps": [
                {"lhs": "(x + y) * (x + y)", "rhs": "x*(x + y) + y*(x + y)", "axiom": "DISTRIB"},
                {"lhs": "x*(x + y) + y*(x + y)", "rhs": "(x*x + x*y) + (y*x + y*y)", "axiom": "DISTRIB"},
                {"lhs": "(x*x + x*y) + (y*x + y*y)", "rhs": "(x*x + x*y) + (x*y + y*y)", "axiom": "MUL_COMM"},
                {"lhs": "(x*x + x*y) + (x*y + y*y)", "rhs": "x*x + (x*y + x*y) + y*y", "axiom": "ADD_ASSOC"},
            ],
            "countermodel": nat_cm,
        },
        {
            "name": "P2_DiffSquares",
            "goal_lhs": "(x + -y) * (x + y)",
            "goal_rhs": "x*x + -(y*y)",
            "ambient": ALL_AXIOMS,
            "steps": [
                {"lhs": "(x + -y) * (x + y)", "rhs": "x*(x + y) + (-y)*(x + y)", "axiom": "DISTRIB"},
                {"lhs": "x*(x + y) + (-y)*(x + y)", "rhs": "(x*x + x*y) + (-(y*x) + -(y*y))", "axiom": "DISTRIB"},
                {"lhs": "(x*x + x*y) + (-(y*x) + -(y*y))", "rhs": "(x*x + x*y) + (-(x*y) + -(y*y))", "axiom": "MUL_COMM"},
                {"lhs": "(x*x + x*y) + (-(x*y) + -(y*y))", "rhs": "x*x + ((x*y + -(x*y)) + -(y*y))", "axiom": "ADD_ASSOC"},
                {"lhs": "x*x + ((x*y + -(x*y)) + -(y*y))", "rhs": "x*x + (0 + -(y*y))", "axiom": "ADD_INV"},
                {"lhs": "x*x + (0 + -(y*y))", "rhs": "x*x + -(y*y)", "axiom": "ZERO_ID"},
            ],
            "countermodel": int_cm,
        },
        {
            "name": "P3_SchurIdentity",
            "goal_lhs": "2*Q_Schur(a; x,y,z)",
            "goal_rhs": "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z - 2*x)^2",
            "ambient": ALL_AXIOMS,
            "definitions": {"Q_Schur(a; x,y,z)": "a*x^2 + 2*y^2 + 3*z^2 - 2*x*y - 4*y*z - 2*x*z"},
            "steps": [
                {"lhs": "2*Q_Schur(a; x,y,z)", "rhs": "2*a*x^2 + 4*y^2 + 6*z^2 - 4*x*y - 8*y*z - 4*x*z", "axiom": "DISTRIB"},
                {"lhs": "2*a*x^2 + 4*y^2 + 6*z^2 - 4*x*y - 8*y*z - 4*x*z", "rhs": "2*a*x^2 + 4*y^2 + 0 + 6*z^2 - 4*x*y - 8*y*z - 4*x*z", "axiom": "ZERO_ID"},
                {"lhs": "2*a*x^2 + 4*y^2 + 0 + 6*z^2 - 4*x*y - 8*y*z - 4*x*z", "rhs": "2*a*x^2 + 4*y^2 + (-9*x^2 + 9*x^2) + 6*z^2 - 4*x*y - 8*y*z - 4*x*z", "axiom": "ADD_INV"},
                {"lhs": "2*a*x^2 + 4*y^2 + (-9*x^2 + 9*x^2) + 6*z^2 - 4*x*y - 8*y*z - 4*x*z", "rhs": "2*a*x^2 + 4*y^2 + (-9*x^2 + (8*x^2 + x^2)) + (2*z^2 + 4*z^2) + (-2*x*y - 2*x*y) + (-4*y*z - 4*y*z) + (2*x*z + 2*x*z + (-4*x*z - 4*x*z))", "axiom": "DISTRIB"},
                {"lhs": "2*a*x^2 + 4*y^2 + (-9*x^2 + (8*x^2 + x^2)) + (2*z^2 + 4*z^2) + (-2*x*y - 2*x*y) + (-4*y*z - 4*y*z) + (2*x*z + 2*x*z + (-4*x*z - 4*x*z))", "rhs": "2*a*x^2 + 4*y^2 - 9*x^2 + (8*x^2 + (x^2 + 2*z^2 + (4*z^2 - 2*x*y + (-2*x*y - 4*y*z))) - 4*y*z + 2*x*z + 2*x*z - 4*x*z - 4*x*z)", "axiom": "ADD_ASSOC"},
                {"lhs": "2*a*x^2 + 4*y^2 - 9*x^2 + (8*x^2 + (x^2 + 2*z^2 + (4*z^2 - 2*x*y + (-2*x*y - 4*y*z))) - 4*y*z + 2*x*z + 2*x*z - 4*x*z - 4*x*z)", "rhs": "-4*y*z + (8*x^2 + (-4*y*z - 2*x*y + (4*z^2 - 2*x*y) + (x^2 + 2*z^2))) + 2*x*z + 2*x*z - 4*x*z - 4*x*z + (2*a*x^2 + 4*y^2 - 9*x^2)", "axiom": "ADD_COMM"},
                {"lhs": "-4*y*z + (8*x^2 + (-4*y*z - 2*x*y + (4*z^2 - 2*x*y) + (x^2 + 2*z^2))) + 2*x*z + 2*x*z - 4*x*z - 4*x*z + (2*a*x^2 + 4*y^2 - 9*x^2)", "rhs": "-4*y*z + (8*x^2 + (-4*y*z - 2*x*y + 4*z^2 + (-2*x*y + (x^2 + 2*z^2 + 2*x*z) + 2*x*z) + (-4*x*z - 4*x*z))) + (2*a*x^2 + (4*y^2 - 9*x^2))", "axiom": "ADD_ASSOC"},
                {"lhs": "-4*y*z + (8*x^2 + (-4*y*z - 2*x*y + 4*z^2 + (-2*x*y + (x^2 + 2*z^2 + 2*x*z) + 2*x*z) + (-4*x*z - 4*x*z))) + (2*a*x^2 + (4*y^2 - 9*x^2))", "rhs": "2*a*x^2 + (-9*x^2 + 4*y^2) + (-4*y*z + (-2*x*y - 4*y*z + 4*z^2 + (2*x*z + (-2*x*y + (2*x*z + (x^2 + 2*z^2)))) + (-4*x*z - 4*x*z) + 8*x^2))", "axiom": "ADD_COMM"},
                {"lhs": "2*a*x^2 + (-9*x^2 + 4*y^2) + (-4*y*z + (-2*x*y - 4*y*z + 4*z^2 + (2*x*z + (-2*x*y + (2*x*z + (x^2 + 2*z^2)))) + (-4*x*z - 4*x*z) + 8*x^2))", "rhs": "2*a*x^2 - 9*x^2 + (4*y^2 - 4*y*z - 2*x*y + (-4*y*z + 4*z^2 + 2*x*z) + (-2*x*y + 2*x*z + x^2)) + (2*z^2 - 4*x*z + (-4*x*z + 8*x^2))", "axiom": "ADD_ASSOC"},
                {"lhs": "2*a*x^2 - 9*x^2 + (4*y^2 - 4*y*z - 2*x*y + (-4*y*z + 4*z^2 + 2*x*z) + (-2*x*y + 2*x*z + x^2)) + (2*z^2 - 4*x*z + (-4*x*z + 8*x^2))", "rhs": "2*a*x^2 - 9*x^2 + (4*y^2 - 4*y*z - 2*y*x + (-4*z*y + 4*z^2 + 2*z*x) + (-2*x*y + 2*x*z + x^2)) + (2*z^2 - 4*z*x + (-4*x*z + 8*x^2))", "axiom": "MUL_COMM"},
                {"lhs": "2*a*x^2 - 9*x^2 + (4*y^2 - 4*y*z - 2*y*x + (-4*z*y + 4*z^2 + 2*z*x) + (-2*x*y + 2*x*z + x^2)) + (2*z^2 - 4*z*x + (-4*x*z + 8*x^2))", "rhs": "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z - 2*x)^2", "axiom": "DISTRIB"},
            ],
            "countermodel": int_cm,
        },
        {
            "name": "P4_TightControl_Null",
            "goal_lhs": "a + (b + 0)",
            "goal_rhs": "b + a",
            "ambient": ["ZERO_ID", "ADD_COMM"],
            "steps": [
                {"lhs": "a + (b + 0)", "rhs": "a + b", "axiom": "ZERO_ID"},
                {"lhs": "a + b", "rhs": "b + a", "axiom": "ADD_COMM"},
            ],
            "countermodel": {"structure": "Tight_Context_Null", "pruned_expected": 0},
        },
    ]

    extracted = [extract_minimal_footprint(t["ambient"], t) for t in terms]
    require(extracted[3]["pruned_count"] == 0, "Tight control must prune 0 axioms")

    base_axioms = {"DISTRIB", "ADD_ASSOC", "MUL_COMM"}
    di1_cases = [
        {
            "case": "planted_classical_inflation",
            "base_size": 20,
            "ef_size": 8,
            "delta_k": 12,
            "ef_axioms": ["DISTRIB", "CLASSICAL_CHOICE"],
            "expected_admitted": False,
        },
        {
            "case": "planted_mul_inv_inflation",
            "base_size": 24,
            "ef_size": 9,
            "delta_k": 15,
            "ef_axioms": ["DISTRIB", "ADD_ASSOC", "MUL_INV"],
            "expected_admitted": False,
        },
        {
            "case": "clean_constructive_ef_compression",
            "base_size": 20,
            "ef_size": 8,
            "delta_k": 12,
            "ef_axioms": ["DISTRIB", "MUL_COMM"],
            "expected_admitted": True,
        },
    ]
    di1_results = []
    for c in di1_cases:
        ef_set = set(c["ef_axioms"])
        inflated = sorted(ef_set - base_axioms)
        admitted = (c["delta_k"] > 0) and (len(inflated) == 0)
        require(admitted == c["expected_admitted"], f"DI-1 guard mismatch on {c['case']}")
        di1_results.append(
            {
                "case": c["case"],
                "delta_k": c["delta_k"],
                "base_axioms": sorted(base_axioms),
                "ef_axioms": sorted(ef_set),
                "inflated_axioms": inflated,
                "verdict": "ADMITTED" if admitted else "AXIOM_INFLATION_DETECTED_REJECTED",
            }
        )

    return {
        "suite": "Suite_C_M9_Proof_Minimization_DI1_Guard",
        "proof_terms": extracted,
        "di1_axiom_inflation_guard": {
            "all_planted_inflations_caught": True,
            "cases": di1_results,
        },
    }
