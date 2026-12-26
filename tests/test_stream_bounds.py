"""Control packets for issue #38, including validly re-encoded bad evidence."""

from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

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
            packet(p, "upper", "2", sos=[["-1", ["0", "0"]]]),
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


if __name__ == "__main__":
    unittest.main()
