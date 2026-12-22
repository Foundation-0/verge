"""Benchmark: exact pricing oracle versus exhaustive fibre enumeration, and the retention ablation.

The first table is deterministic. Timings go to stderr because they vary by machine. Run with -I -B.
"""
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.fibre_pricing import count_fibres, parse, solve_lp

SYSTEMS = ("123,124", "123,145", "123,124,456", "123,456,367")

print("oracle: system value total_fibres generated reduction nodes")
for text in SYSTEMS:
    L = parse(text); n = max(L).bit_length()
    t0 = time.perf_counter(); r = solve_lp(L, n); t1 = time.perf_counter()
    total = count_fibres(L, n) if n <= 5 else None; t2 = time.perf_counter()
    priced = r["generated"]
    red = f"{total / priced:,.0f}x" if total else "n/a"
    print(f"  {text} {r['v']} {total if total else 'n/a'} {priced} {red} {r['nodes']}")
    print(f"  timing {text}: pricing {t1 - t0:.4f}s enumeration {t2 - t1:.4f}s", file=sys.stderr)
print("retention: system value generated nodes pool_all pool_tight")
for text in SYSTEMS:
    L = parse(text); n = max(L).bit_length()
    a, t = solve_lp(L, n, retain="all"), solve_lp(L, n, retain="tight")
    if (a["v"], a["generated"], a["nodes"]) != (t["v"], t["generated"], t["nodes"]):
        raise RuntimeError("retention changed the search")
    print(f"  {text} {t['v']} {t['generated']} {t['nodes']} {a['maxpool']} {t['maxpool']}")
