"""Independent coefficient anchors, text round-trip and compiled sparse convolution."""
import ast
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from fractions import Fraction as Q

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certificates as cert


def require(condition, diagnosis):
    if not condition:
        raise ValueError(diagnosis)


def rejects(fn, *args):
    try:
        fn(*args)
    except (ValueError, TypeError):
        return
    raise ValueError(f"accepted corrupt input to {fn.__name__}")


def read_polynomial(source):
    """Parse the emitted arithmetic subset independently of the Lean pretty-printer."""
    def polynomial(node):
        if isinstance(node, ast.Name):
            return cert.variable(node.id)
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return cert.as_poly(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -1 * polynomial(node.operand)
        if isinstance(node, ast.BinOp):
            left, right = polynomial(node.left), polynomial(node.right)
            if isinstance(node.op, ast.Add):
                return left + right
            if isinstance(node.op, ast.Mult):
                return left * right
        raise ValueError("unexpected polynomial operator")
    return polynomial(ast.parse(" ".join(source.split()), mode="eval").body)


def inspect_lean(text, original):
    pattern = (r"theorem (\w+) \([\w ]+ : Int\) :\n    \(0 : Int\) < (\d+) ∧\n"
               r"    (.*?) =\n      (.*?) := by\n  constructor\n  · decide\n  · grobner")
    found = re.findall(pattern, text, flags=re.S)
    require([row[0] for row in found] == list(original), "missing Lean identity")
    for name, denom, lhs, rhs in found:
        expected = int(denom) * original[name].delta
        require(0 < int(denom) and read_polynomial(lhs) == expected, "incorrect law " + name)
        require(read_polynomial(rhs) == expected, "incorrect witness " + name)


def inspect_c(source, original):
    data = source.split("static const law laws[] = ", 1)[1].split(";", 1)[0]
    rows = json.loads(data.replace("{", "[").replace("}", "]"))
    require([row[0] for row in rows] == list(original), "missing C identity")
    for name, variables, lhs, count, rhs in rows:
        def decode(poly):
            denom, n, terms = poly
            result = {}
            for key, coeff in terms:
                factors = []
                for symbol in variables.split(","):
                    factors.extend([symbol] * (key & 7))
                    key >>= 3
                require(not key and denom > 0, "C packing or scale")
                result[tuple(factors)] = Q(coeff, denom)
            require(len(result) == n == len(terms), "C term count")
            return result
        require(decode(lhs) == original[name].delta, "C coefficient round-trip")
        products = tuple((decode(w), decode(r)) for w, r in rhs)
        require(count == len(products) and products == original[name].products,
                "C witness round-trip")


def main():
    field = (
        (0, Q(-1, 2), Q(2, 3), Q(7, 5)),
        (Q(-1, 2), 0, Q(-3, 4), Q(5, 6)),
        (Q(2, 3), Q(3, 4), 0, Q(-5, 7)),
        (Q(7, 5), Q(-5, 6), Q(5, 7), 0),
    )
    original = {law.name: law for law in cert.inventory(field)}
    require(len(original) == 19, "law inventory")
    alt = original["alt_top_energy"]
    fractions = [alt.delta[("X1", "X1")], alt.delta[("X2", "X2")],
                 original["alt_orbit_energy"].delta[("X1",) * 4]]
    require(fractions == [Q(3, 2), Q(7, 2), Q(7, 4)], "fractional coefficients changed")
    require(original["alt_joint_balance"].delta[("X0",) * 4] == Q(3, 2), "joint quartic")
    require(original["alt_joint_balance"].delta.get(("U0", "U0", "h")) == Q(3, 2), "joint loss")
    require(original["em_shell"].delta[("U0", "U0")] == -1, "metric sign")
    for i in range(4):
        for j in range(4):
            value = original[f"em_K{i}"].delta.get((f"X{j}",), 0)
            require(value == -field[i][j], "momentum coefficient")
    witness = cert.certify(alt)
    require(witness.delta.denom == 16 and witness.delta.recover() == alt.delta, "clearing")
    require([math.floor(v) for v in fractions] == [1, 3, 1], "v1 counterexample")
    require([v * math.lcm(2, 4) for v in fractions] == [6, 14, 7], "LCM witness")
    require(alt.products[0][1][("X1", "X2", "h")] == Q(-1, 2), "top residual")
    perturbation = Q(1, 2**54) * cert.variable("X1") * cert.variable("X1")
    bad = cert.Law("near_miss", alt.delta + perturbation, alt.products)
    cert.clear(bad.delta, 2**54)
    rejects(cert.certify, bad)
    rejects(cert.clear, alt.delta, 0)
    rejects(cert.clear, alt.delta, -2)
    rejects(cert.clear, alt.delta, 1)
    rejects(cert.clear, alt.delta, 2**60)
    rejects(cert.clear, cert.as_poly(2**57), 1)
    rejects(cert.as_poly, 1.25)
    invalid = ((0, Q(1, 2), Q(2, 3), Q(7, 5)), *field[1:])
    rejects(tuple, cert.electromagnetic(invalid))
    rejects(tuple, cert.electromagnetic(field[:3]))
    rejects(tuple, cert.electromagnetic(((0.0, *field[0][1:]), *field[1:])))
    zero = ((0,) * 4,) * 4
    free = {law.name: law for law in cert.electromagnetic(zero)}
    cleared = tuple(cert.certify(identity) for identity in free.values())
    inspect_c(cert.c_source(cleared), free)
    inspect_lean(cert.lean_source(cleared), free)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        rejects(cert.emit_laws, root, [])
        rejects(cert.emit_laws, root, [alt, alt])
        require(cert.emit_laws(root, cert.top("fit_", (1, Q(9, 8), 4))) == 2, "top subset")
        require(cert.emit(root, field) == 19, "emission count")
        lean = root.joinpath("GeneratedCert.lean").read_text(encoding="utf-8")
        c = root.joinpath("replay.c").read_text(encoding="utf-8")
        require(all(t not in lean + c for t in ("/", "Div", "sorry", "axiom")), "unsafe text")
        inspect_lean(lean, original)
        inspect_c(c, original)
        subprocess.run(["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                        "replay.c", "-o", "replay"], cwd=root, check=True)
        replay = json.loads(subprocess.check_output(["./replay"], cwd=root))
        require(replay == {"identities": 19, "negative_controls": 76, "residual": 0},
                "compiled replay")
    print(json.dumps({"v1_floor": [1, 3, 1], "scale": 4, "cleared": [6, 14, 7],
                      "roundtrip_lean": len(original), "dense_field_c": replay}, sort_keys=True))


if __name__ == "__main__":
    main()
