"""Produce self-contained C controllers and checked integer polynomial certificates."""
import argparse
import csv
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import certificates
import discovery
import lorentz


def compile_em(rows, h, directory):
    f = lorentz.discover(rows)
    header = lorentz.model_header(f, h)
    count = certificates.emit(directory, f)
    for filename in ("check.h", "control.h"):
        shutil.copyfile(ROOT / filename, directory / filename)
    (directory / "model.h").write_text(header, encoding="ascii")
    cyclic = [i for i in range(4) if all(f[j][i] == 0 for j in range(i))]
    return {"family": "constant_em", "step": str(h), "identities": count,
            "field": [[str(x) for x in row] for row in f],
            "field_invariants": list(map(str, lorentz.casimirs(f))),
            "cyclic_components": cyclic}


def compile_trace(rows, sigma, directory):
    result = discovery.identify(rows, sigma)
    if result.status != discovery.OK:
        raise ValueError(f"{result.status} ({result.metrics['reason']})")
    coeff = result.coefficients
    family = "top" if len(rows[0]) == 3 else "orbit"
    choices = {"top": ((1, 2, 4), (1, Q(3, 2), Q(7, 2))),
               "orbit": ((2, 1), (Q(3, 2), Q(7, 4)))}
    if coeff not in choices[family]:
        raise ValueError("no certified branch bounds for fitted coefficients")
    alternate = coeff == choices[family][1]
    laws = (certificates.top("", coeff) if family == "top"
            else certificates.spring("", *coeff))
    count = certificates.emit_laws(directory, laws)
    # Pin the specialization. The top API takes principal, right-handed coordinates.
    controller = (ROOT / "branch.h").read_text(encoding="ascii")
    flags = "#undef BRANCH_ALT_TOP\n#undef BRANCH_ALT_ORBIT\n"
    if alternate:
        flags += f"#define BRANCH_ALT_{family.upper()} 1\n"
    (directory / "control.h").write_text(flags + controller, encoding="ascii")
    return {"family": family, "identities": count, "sigma": str(sigma),
            "coefficients": list(map(str, coeff)), "status": result.status,
            "statistics": {k: str(v) for k, v in result.metrics.items()}}


def publish(source, destination, *, step=None, sigma=None):
    if destination.exists() or destination.is_symlink():
        raise FileExistsError("output already exists")
    if (step is None) == (sigma is None):
        raise ValueError("choose one front end")
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    with TemporaryDirectory(dir=destination.parent) as name:
        staging = Path(name) / "controller"
        staging.mkdir()
        if step is not None:
            report = compile_em(lorentz.observations(source), step, staging)
        else:
            with source.open(encoding="ascii", newline="") as stream:
                rows = [tuple(map(int, row)) for row in csv.reader(stream, strict=True)]
            report = compile_trace(rows, sigma, staging)
        report["input_sha256"] = digest
        if digest != hashlib.sha256(source.read_bytes()).hexdigest():
            raise ValueError("input changed")
        (staging / "report.json").write_text(
            json.dumps(report, sort_keys=True, indent=2) + "\n", encoding="ascii")
        staging.rename(destination)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--step", type=Q, help="proper time step for exact EM pairs")
    mode.add_argument("--sigma", type=Q, help="per-axis noise for a 50 Hz integer trace")
    args = parser.parse_args()
    try:
        report = publish(args.source, args.out, step=args.step, sigma=args.sigma)
    except (ValueError, OSError, csv.Error, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
