#!/usr/bin/env python3
"""Mutation sweep of the independent checker (measures, does not gate).

For every call `require(cond, ...)` in verify.py, one at a time, the condition is replaced by
`True or (cond)`, the mutated checker is executed in a fresh namespace, and Part A plus the
negative controls of Part B are run on the committed certificate (no regeneration). A gate is
"noticed" when the mutated checker rejects the committed certificate or a negative control
fails, with VerificationError or any other exception (verify.py then exits nonzero);
otherwise the mutant "survives": no check of verify.py would notice that this gate was
removed. The test and the byte regeneration are not run here.

Usage: python3 -I -B results/m13-lmi-lakatos/gate_sweep.py [line ...]
Prints one JSON object. Slow: every surviving mutant runs all negative controls.
"""

from __future__ import annotations

import ast
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "verify.py"


def gate_sites(text: str) -> list[tuple[int, int, int, int, str, str]]:
    """(line, col, end_line, end_col, error code, enclosing function) of every require call."""
    tree = ast.parse(text)
    sites = []
    for func in ast.walk(tree):
        if not isinstance(func, ast.FunctionDef):
            continue
        for node in ast.walk(func):
            if not (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)):
                continue
            if node.func.id != "require" or not node.args:
                continue
            cond = node.args[0]
            code = "?"
            if len(node.args) > 1 and isinstance(node.args[1], ast.Constant):
                code = str(node.args[1].value)
            site = (cond.lineno, cond.col_offset, cond.end_lineno, cond.end_col_offset, code)
            sites.append(site + (func.name,))
    # a require inside a nested function is found from both functions: keep the innermost
    best: dict[tuple, tuple] = {}
    for site in sites:
        best[site[:5]] = site
    return sorted(best.values())


def mutate(lines: list[str], site: tuple) -> str:
    l0, c0, l1, c1 = site[:4]
    out = list(lines)
    if l0 == l1:
        s = out[l0 - 1]
        out[l0 - 1] = s[:c0] + "True or (" + s[c0:c1] + ")" + s[c1:]
    else:
        s = out[l1 - 1]
        out[l1 - 1] = s[:c1] + ")" + s[c1:]
        s = out[l0 - 1]
        out[l0 - 1] = s[:c0] + "True or (" + s[c0:]
    return "\n".join(out)


def run_mutant(source: str) -> tuple[str, str]:
    """("rejected", error code), ("crashed", exception name) or ("survived", "")."""
    namespace = {"__name__": "verify_mutant", "__file__": str(SOURCE)}
    exec(compile(source, str(SOURCE), "exec"), namespace)
    cert, _ = namespace["load_certificate"](namespace["CERT_PATH"])
    try:
        namespace["check_certificate"](cert)
        namespace["run_negative_controls"](cert)
    except namespace["VerificationError"] as exc:
        return "rejected", str(exc).split(":")[0]
    except Exception as exc:  # a crash of the mutated checker also makes verify.py exit nonzero
        return "crashed", type(exc).__name__
    return "survived", ""


def main(argv: list[str]) -> int:
    text = SOURCE.read_text(encoding="utf-8")
    lines = text.split("\n")
    only = {int(a) for a in argv}
    survived = []
    crashed = []
    noticed = 0
    total = 0
    by_function: dict[str, list[int]] = {}
    for site in gate_sites(text):
        if only and site[0] not in only:
            continue
        total += 1
        outcome, how = run_mutant(mutate(lines, site))
        hit = outcome != "survived"
        if outcome == "crashed":
            crashed.append({"line": site[0], "code": site[4], "exception": how})
        entry = by_function.setdefault(site[5], [0, 0])
        entry[0] += 1
        if hit:
            noticed += 1
            entry[1] += 1
        else:
            survived.append({"line": site[0], "code": site[4], "function": site[5]})
        print(f"line {site[0]} {site[4]} {'noticed' if hit else 'SURVIVED'}", file=sys.stderr)
    out = {
        "gates": total,
        "noticed": noticed,
        "survived": len(survived),
        "noticed_by_a_crash_not_a_rejection": crashed,
        "gates_and_noticed_by_function": {k: by_function[k] for k in sorted(by_function)},
        "survivors": survived,
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
