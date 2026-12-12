"""One isolation mode. The only stdout is the deterministic machine-readable report."""
import ast
from fractions import Fraction as Q
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import compiler
import lorentz
import r5
import test_certificates
import test_discovery

SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
       "-fno-omit-frame-pointer", "-no-pie"]


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def execute(args):
    outcome = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=100)
    if outcome.returncode or outcome.stderr:
        raise RuntimeError(f"{args} exited {outcome.returncode}: {outcome.stderr.decode()[-3000:]}")
    return json.loads(outcome.stdout)


def compile_run(folder, name, sanitize):
    target = folder / name
    subprocess.run([*r5.CC, *(SAN if sanitize else []), folder / (name + ".c"),
                    "-lm", "-o", target], check=True)
    return execute([target])


def digest_outputs(directory):
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(directory.iterdir()) if p.is_file()}


def check_measurement(result, h):
    check(result["steps"] == 100000 and result["h"] == h, "wrong horizon")
    exact = h == 2
    check(result["integer_replay"] == exact, "wrong replay mode")
    method = result["cayley"]
    drift = method["max_abs_drift"]
    check(method["min_u0"] >= 1 and len(drift) == 12, "future or metric inventory")
    if exact:
        check(max(drift) == 0 and method["end_x_u"] == [375000, 225000, 0, 200000, 1.5, 0.5, 0, 1],
              "exact endpoint mismatch")
    else:
        check(drift[0] < 1e-12 and max(drift) < 1e-10, "roundoff exceeded budget")
    # RK4 acting on the rotating mode has squared gain 1 - h^6/72 + h^8/576.
    gain = 1 - Q(h)**6 / 72 + Q(h)**8 / 576
    predicted = 0.25 * (1 - float(gain)**100000)
    check(abs(result["rk4"]["max_abs_drift"][0] - predicted) < 5e-12, "RK4 drift check")


def em(folder, h, sanitize):
    report = compiler.publish(ROOT / "examples/pairs.csv", folder, step=h)
    check(report["cyclic_components"] == [0, 1, 3], "gauge")
    f = tuple(tuple(map(Q, row)) for row in report["field"])
    laws = {law.name: law for law in compiler.certificates.inventory(f)}
    test_certificates.inspect_lean((folder / "GeneratedCert.lean").read_text(), laws)
    test_certificates.inspect_c((folder / "replay.c").read_text(), laws)
    for name in ("check.h", "model.h", "GeneratedCert.lean", "replay.c"):
        text = (folder / name).read_text()
        check("/" not in text and "Div" not in text, "division in certificate")
    files = digest_outputs(folder)
    for name in ("test_em.c", "benchmark.c"):
        shutil.copyfile(ROOT / name, folder / name)
    tests = {p: compile_run(folder, p, sanitize) for p in ("replay", "test_em", "benchmark")}
    check_measurement(tests["benchmark"], h)
    check(tests["replay"]["identities"] == 19, "incomplete replay")
    return dict(tests, generated=files, report=report)


def classical(folder, sanitize):
    results = {}
    for name, simulator, coeff in [
            ("top", test_discovery.top, (1, 2, 4)),
            ("orbit", test_discovery.orbit, (2, 1)),
            ("top_alt", test_discovery.top, (1, Q(3, 2), Q(7, 2))),
            ("orbit_alt", test_discovery.orbit, (Q(3, 2), Q(7, 4)))]:
        rows = test_discovery._measure(simulator(coeff), 0, 12345)
        trace = folder / (name + ".csv")
        trace.write_text("".join(",".join(map(str, r)) + "\n" for r in rows))
        out = folder / name
        report = compiler.publish(trace, out, sigma=Q(0))
        check(report["coefficients"] == list(map(str, coeff)), "trace specialization")
        tests = (ROOT / "test_branch.c").read_text().replace('"branch.h"', '"control.h"')
        (out / "test_branch.c").write_text(tests)
        results[name] = {"branch": compile_run(out, "test_branch", sanitize),
                         "laws": compile_run(out, "replay", sanitize),
                         "coefficients": report["coefficients"]}
    failed = folder / "invalid"
    try:
        compiler.publish(trace, failed, sigma=Q(1, 100))
    except ValueError as exc:
        check("ABSTAIN_LOW_SNR" in str(exc), "incorrect noise fault")
    else:
        raise RuntimeError("compiled unresolved trace")
    check(not failed.exists(), "partial publication")
    return results


def dense(folder, sanitize):
    # A different field, both field invariants nonzero, with all six entries excited.
    f = ((0, 1, 2, -1), (1, 0, 3, -2), (2, -3, 0, 1), (-1, 2, -1, 0))
    c = lorentz.cayley(f, Q(1, 10))
    pairs = [(Q(1, 10), u, lorentz.mv(c, u))
             for _, u, _ in lorentz.observations(ROOT / "examples/pairs.csv")]
    folder.mkdir()
    model = compiler.compile_em(pairs, Q(1, 10), folder)
    check(model["field_invariants"] == ["8", "2"], "dense field")
    (folder / "dense.c").write_text('''#include "control.h"
#include <stdio.h>

int main(void)
{
    vg_state a = {{0}, {1,0,0,0}};
    if (vg_step(&a, &a) != VG_OK) return 1;
    const long double expected[] = {42001, 5620, 7240, -3940};
    for (int j = 0; j < 4; ++j)
        if (fabsl(40799*a.u[j] - expected[j]) > 1e-12L) return 1;
    puts("true");
    return 0;
}
''')
    check(compile_run(folder, "dense", sanitize), "dense C step")
    return compile_run(folder, "replay", sanitize)


def main(folder, sanitize):
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    for path in ROOT.glob("*.py"):
        check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_text()))),
              "bare Python assertion in " + path.name)
    folder.mkdir()
    tests = {"exact": em(folder / "exact", Q(2), sanitize),
             "small": em(folder / "small", Q(1, 8), sanitize),
             "classical": classical(folder, sanitize),
             "dense_field": dense(folder / "dense", sanitize)}
    if not sanitize:
        flags = ["-I", "-B"]
        if sys.flags.optimize:
            flags.append("-O")
        if "error" in sys.warnoptions:
            flags += ["-W", "error"]
        for name in ("certificates", "lorentz", "discovery", "reproduce"):
            tests[name] = execute([sys.executable, *flags, ROOT / ("test_" + name + ".py")])
        tests["r5"] = r5.campaign(folder / "exact/model.h")
    print(json.dumps(tests, sort_keys=True, allow_nan=False, indent=2))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), "--sanitize" in sys.argv[2:])
