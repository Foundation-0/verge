"""Exact fibre-pricing oracle: controls, independent replay, tampers and the retention ablation.

Controls: {123,124} = 27/55 and {123,145} = 23/47. Every fibre the oracle returns is re-checked against
the definition (`is_fibre`), every dual fibre must be tight for the optimal weights, and a target raised by
1/10000 must be refuted by an explicit fibre. Run with -I -B.
"""
from fractions import Fraction as Fr
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.fibre_pricing import Cube, Oracle, count_fibres, is_fibre, mem, parse, solve_lp

out = []


def check(label, ok, detail):
    if ok is not True:
        raise RuntimeError("FAILED " + label + " " + str(detail))
    out.append(f"PASS {label}: {detail}")


def rejects(label, fn):
    try:
        fn()
    except RuntimeError as e:
        check(label, str(e).startswith("CHECK FAILED"), "rejected")
        return
    raise RuntimeError("FAILED " + label + " accepted")


CONTROLS = (("123,124", Fr(27, 55), 2216, 13), ("123,145", Fr(23, 47), 808154, 23))


def controls():
    for text, value, total, nodes in CONTROLS:
        L = parse(text); n = max(L).bit_length()
        r = solve_lp(L, n)
        w = r["w"]
        check(f"control {text} value", r["v"] == value, f"{value}")
        check(f"control {text} fibre count", count_fibres(L, n) == total, f"{total} fibres by exhaustive recursion")
        check(f"control {text} pricing", r["generated"] == 3 and r["nodes"] == nodes,
              f"{r['generated']} of {total} fibres generated (full cube included), {r['nodes']} oracle nodes, "
              f"reduction {round(total / r['generated']):,}x")
        C = r["oracle"].C
        check(f"control {text} dual is tight", sum(r["dual"].values()) == 1 and all(
            is_fibre(G, L, n) and sum(a * b for a, b in zip(w, C.freqs(G))) == value * G.bit_count()
            for G in r["dual"]), f"{len(r['dual'])} fibres in the optimal dual, each a fibre and tight")
        O = Oracle(L, n)
        bad = value + Fr(1, 10000)
        mn, G = O.solve(w, bad)
        check(f"control {text} raised target refuted", mn < 0 and is_fibre(G, L, n), "explicit violating fibre")
        mn, G = O.solve(w, value)
        check(f"control {text} sharp target", mn == 0 and G is None, "no fibre below the value")


def ablation():
    for text, pool_all, pool_tight in (("123,124", 3, 2), ("123,145", 3, 2), ("123,124,456", 7, 4), ("123,456,367", 7, 5)):
        L = parse(text); n = max(L).bit_length()
        a, t = solve_lp(L, n, retain="all"), solve_lp(L, n, retain="tight")
        same = (a["v"], a["generated"], a["rounds"], a["nodes"]) == (t["v"], t["generated"], t["rounds"], t["nodes"])
        check(f"ablation {text}", same and (a["maxpool"], t["maxpool"]) == (pool_all, pool_tight),
              f"value, generated={t['generated']}, rounds={t['rounds']}, nodes={t['nodes']} identical; "
              f"master pool {a['maxpool']} -> {t['maxpool']}")


def tampers():
    L = parse("123,124"); n = 4
    r = solve_lp(L, n)
    G = next(iter(r["dual"]))
    check("is_fibre accepts a dual fibre", is_fibre(G, L, n), "positive control")
    for name, bad in (("drop a member", G & ~(1 << mem(G)[-1])), ("empty family", 0), ("set outside the cube", G | 1 << (1 << n))):
        check("not a fibre: " + name, not is_fibre(bad, L, n), "rejected by the definition")
    O = Oracle(L, n)
    rejects("weights not constant on point orbits", lambda: O.solve([1, 2, 1, 1], Fr(1, 2)))
    rejects("unknown retention rule", lambda: solve_lp(L, n, retain="some"))
    check("cube is shared", Cube(4) is Cube(4), "one table per n")


if __name__ == "__main__":
    controls()
    ablation()
    tampers()
    print("\n".join(out))
