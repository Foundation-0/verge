"""Control packets for issue #38, including validly re-encoded bad evidence."""

from fractions import Fraction as Q
from io import StringIO
from itertools import permutations
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from studies.stream_pencils import controls, holdouts, search
from verge.stability import Pencil
from verge.stream_bounds import Bracket, Problem, Verifier, digest, encode, event, replay

SCHUR = Pencil([[1, 0, 0], [0, 0, 0], [0, 0, 0]],
               [[0, -1, -1], [-1, 2, -2], [-1, -2, 3]])
PHI = Pencil([[1, 0], [0, 1]], [[0, -1], [-1, -1]])
EPS = Q(1, 100)


def packet(problem, kind, alpha, **data):
    role = "refuter" if kind == "lower" else "prover"
    return event(digest(problem.context()), role, 1, 0, [], kind, alpha=alpha, **data)


class ReplayTests(unittest.TestCase):
    def test_calibration(self):
        problem = Problem(SCHUR, Bracket(0, 8), EPS)
        lower = packet(problem, "lower", "0", vector=["2", "5", "4"])
        upper = packet(problem, "upper", "9/2", sos=[
            ["2", ["-1/2", "1", "-1"]], ["1", ["-2", "0", "1"]]])
        for first, second in permutations((lower, upper)):
            v = Verifier(problem)
            self.assertEqual(v.accept(first), Q(9, 2))
            self.assertEqual(v.bounds.status(EPS), "open")
            self.assertIsNone(v.accept(first))
            self.assertEqual(v.accept(second), Q(9, 2))
            self.assertEqual(v.bounds, Bracket(Q(9, 2), Q(9, 2)))
            self.assertEqual(v.bounds.status(EPS), "exact")

    def test_late_witness_and_duplicate(self):
        problem = Problem(PHI, Bracket(0, 8), EPS)
        lower = packet(problem, "lower", "8/5", vector=["2", "3"])
        upper = packet(problem, "upper", "13/8", sos=[
            ["13/8", ["1", "-8/13"]], ["1/104", ["0", "1"]]])
        for order in permutations((lower, upper, lower)):
            bounds = replay(problem, map(encode, order))
            self.assertEqual(bounds, Bracket(Q(21, 13), Q(13, 8)))
            self.assertEqual(bounds.width, Q(1, 104))
            self.assertEqual(bounds.status(EPS), "tolerance")
        v = Verifier(problem)
        newer = event(v.pin, "refuter", 2, 1, [], "lower", alpha="321/200", vector=["5", "7"])
        self.assertEqual(v.accept(newer), Q(119, 74))
        self.assertLess(Q(8, 5), v.bounds.lo)
        self.assertEqual(v.accept(lower), Q(21, 13))
        self.assertEqual(v.bounds.lo, Q(21, 13))

    def test_untrusted_claims_and_loose_upper(self):
        p = Problem(PHI, Bracket(0, 8), EPS)
        v = Verifier(p)
        for i, kind in enumerate(("candidate", "receipt", "waiting", "terminated")):
            v.accept(event(v.pin, "verifier", i, 0, [], kind, result="exact", lo="2", hi="2"))
        self.assertEqual(v.bounds, p.initial)
        v.accept(packet(p, "upper", "2", sos=[["2", ["1", "-1/2"]], ["1/2", ["0", "1"]]]))
        self.assertEqual(v.bounds, Bracket(0, 2))
        self.assertEqual(v.bounds.status(EPS), "open")

    def test_damage_and_scope(self):
        p = Problem(PHI, Bracket(0, 8), EPS)
        v = Verifier(p)
        good = packet(p, "lower", "8/5", vector=["2", "3"])
        bad = [
            dict(good, data={"alpha": "0", "vector": ["2", "3"]}),
            packet(Problem(PHI, Bracket(0, 8), EPS / 2), "lower", "8/5", vector=["2", "3"]),
            packet(Problem(SCHUR, p.initial, EPS), "lower", "0", vector=["2", "5", "4"]),
            packet(p, "upper", "2", sos=[["2", ["1", "-1/2"]]]),
            # Correct matrix identity, but a negative weight cannot prove PSD.
            packet(p, "upper", "1", sos=[["1", ["1", "-1"]], ["-1", ["0", "1"]]]),
            packet(p, "lower", "21/13", vector=["2", "3"]),
            packet(p, "lower", "1/0", vector=["2", "3"]),
        ]
        for vector in (["1", "0"], ["0", "0"], ["2"], ["2", "3", "4"],
                       [True, "3"], ["2.0", "3"], ["4/2", "3"]):
            bad.append(packet(p, "lower", "8/5", vector=vector))
        for record in bad:
            with self.assertRaises(ValueError):
                v.accept(record)
            self.assertEqual(v.bounds, p.initial)
        self.assertEqual(v.accept(good), Q(21, 13))
        with self.assertRaises(ValueError):
            v.accept(packet(p, "lower", "0", vector=["2", "3"]))
        with self.assertRaises(ValueError):
            replay(p, ['{"seq":1,' + encode(good)[1:]])

    def test_preconditions(self):
        for p in (Pencil([[-1]], [[1]]), Pencil([[1]], [[1]]), Pencil([[1]], [[-9]])):
            with self.assertRaises(ValueError):
                Problem(p, Bracket(0, 8), EPS)
        with self.assertRaises(ValueError):
            Pencil([[1, 2], [0, 1]], [[0, 0], [0, 1]])
        with self.assertRaises(RuntimeError):
            Bracket(0, 8).tighten("lower", Q(9))


def cross_check(a, c, events):
    """Reconstruct a generated trace using only Fraction arithmetic."""
    lo, hi = Q(0), Q(8)
    indices = range(len(a))
    for e in events:
        if e["kind"] not in ("lower", "upper"):
            continue
        data = e["data"]
        alpha = Q(data["alpha"])
        matrix = [[alpha * a[i][j] + c[i][j] for j in indices] for i in indices]
        if e["kind"] == "lower":
            v = list(map(Q, data["vector"]))

            def energy(form):
                return sum(v[i] * form[i][j] * v[j] for i in indices for j in indices)

            if len(v) != len(a) or energy(a) <= 0 or energy(matrix) >= 0:
                raise ValueError("bad witness")
            lo = max(lo, alpha - energy(matrix) / energy(a))
        else:
            for weight, vector in data["sos"]:
                d, v = Q(weight), list(map(Q, vector))
                if d <= 0 or len(v) != len(a):
                    raise ValueError("bad SOS term")
                for i in indices:
                    for j in indices:
                        matrix[i][j] -= d * v[i] * v[j]
            if any(map(any, matrix)):
                raise ValueError("nonzero residual")
            hi = min(hi, alpha)
    return lo, hi


def run_case(pencil, handoff, policy="ray"):
    log = StringIO()
    report = search(pencil, handoff, policy, log)
    lines = log.getvalue().splitlines()
    b = replay(Problem(pencil, Bracket(0, 8), EPS), reversed(lines))
    events = list(map(json.loads, lines))
    if (b.lo, b.hi) != cross_check(pencil.material, pencil.geometric, events):
        raise ValueError("independent reconstruction disagrees")
    if (str(b.lo), str(b.hi)) != (report["lo"], report["hi"]):
        raise ValueError("reported bounds disagree")
    return report, b, events


class SearchTests(unittest.TestCase):
    def test_dyadic_irrational_brackets(self):
        for handoff in ("stream", "batch", "terminal"):
            result, b, _ = run_case(PHI, handoff, "dyadic")
            self.assertEqual(result["status"], "tolerance")
            self.assertLess(b.lo**2 - b.lo, 1)
            self.assertGreater(b.hi**2 - b.hi, 1)
            self.assertLessEqual(b.width, EPS)

    def test_information_changes_actual_probes(self):
        traces = {}
        for handoff in ("stream", "batch", "terminal"):
            result, b, events = run_case(PHI, handoff)
            self.assertEqual(result["budget"], 20)
            self.assertEqual(result["queries"], result["checks"])
            self.assertEqual(result["queries"], result["budget"])
            self.assertEqual(b.status(EPS), "tolerance")
            self.assertLess(b.lo**2 - b.lo, 1)
            self.assertGreater(b.hi**2 - b.hi, 1)
            traces[handoff] = []
            seen = {}
            for e in events:
                for parent in e["parents"]:
                    self.assertIn(parent, seen)
                    self.assertLessEqual(seen[parent]["tick"], e["tick"])
                if e["kind"] == "candidate":
                    traces[handoff].append((e["tick"], e["data"]["alpha"]))
                    for parent in e["parents"]:
                        receipt = seen[parent]
                        owner = seen[receipt["parents"][0]]["role"]
                        if owner != e["role"]:
                            self.assertLessEqual(receipt["data"]["release"], e["tick"])
                seen[e["id"]] = e
            self.assertEqual(len(traces[handoff]), 20)
            self.assertEqual(traces[handoff][:3], [(0, "0"), (0, "4"), (2, "1")])
        self.assertEqual(traces["stream"][3], (3, "5/2"))
        self.assertEqual(traces["terminal"][3], (3, "2"))
        self.assertEqual(traces["batch"][:5], traces["terminal"][:5])
        self.assertNotEqual(traces["batch"], traces["terminal"])

    def test_suite_a(self):
        cases = dict(controls())
        self.assertEqual((cases["Q_Schur"], cases["phi"]), (SCHUR, PHI))
        for name, threshold in (("Q_Schur", Q(9, 2)), ("Q_WCS", Q(247, 210)), ("Q_MM", Q(7, 3))):
            for handoff in ("stream", "batch", "terminal"):
                for policy in ("ray", "dyadic"):
                    report, b, _ = run_case(cases[name], handoff, policy)
                    self.assertLessEqual(b.lo, threshold)
                    self.assertGreaterEqual(b.hi, threshold)
                    self.assertLessEqual(b.width, EPS)
                    self.assertLessEqual(report["queries"], 20)
                    if name == "Q_Schur" and policy == "ray":
                        self.assertEqual(b.width, 0)
                        self.assertIsNone(report["bits_per_query"])

    def test_holdouts_against_original_block(self):
        cases = list(holdouts())
        self.assertEqual(len(cases), 6)
        for i, (name, pencil) in enumerate(cases):
            shift = Q(7 * i + 3, 6)

            def determinant(t):
                return t * (i + 1 + (i % 2) * t) - 1

            for policy in ("ray", "dyadic"):
                for handoff in ("stream", "batch", "terminal"):
                    with self.subTest(case=name, policy=policy, handoff=handoff):
                        result, b, _ = run_case(pencil, handoff, policy)
                        lo, hi = b.lo - shift, b.hi - shift
                        self.assertTrue(lo <= 0 or determinant(lo) <= 0)
                        self.assertTrue(hi >= 0 and determinant(hi) >= 0)
                        self.assertLessEqual(b.width, EPS)
                        self.assertEqual(result["status"], b.status(EPS))
                        self.assertEqual(result["queries"], 20)
                        self.assertEqual(result["checks"], 20)
                        if i % 2:
                            self.assertEqual(result["status"], "tolerance")


if __name__ == "__main__":
    unittest.main()
