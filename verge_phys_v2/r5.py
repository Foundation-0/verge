"""Isolated single-site mutants. Syntax errors and build failures never count as kills."""
from pathlib import Path
from tempfile import TemporaryDirectory
import ast
import json
import os
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CC = ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror"]


def run(args, cwd):
    return subprocess.run(args, cwd=cwd, text=True, capture_output=True, timeout=45)


def mutation_list():
    for filename, target in [("cert", "certificates.py"), ("discovery", "discovery.py"),
                             ("branch", "branch.h"), ("em", None)]:
        for mutation in json.loads((HERE / f"{filename}_mutations.json").read_text()):
            yield [target, *mutation] if target else mutation


def test(directory, filename):
    if filename.endswith(".py"):
        ast.parse((directory / filename).read_text())
        flags = ["-I", "-B"]
        if sys.flags.optimize:
            flags.append("-O")
        if "error" in sys.warnoptions:
            flags.extend(["-W", "error"])
        args = [sys.executable, *flags, "test_" + filename]
        if filename == "discovery.py":
            args.append("--quick")
        result = run(args, directory)
        log = result.stderr.strip().splitlines()
        if result.returncode == 1 and log:
            if log[-1].startswith(("RuntimeError:", "ValueError:")):
                return log[-1].split(":", 1)[0]
            if "CalledProcessError" in log[-1] and "./replay" in log[-1]:
                return "replay rejected"
    else:
        program = "test_branch.c" if filename == "branch.h" else "test_em.c"
        subprocess.run([*CC, program, "-lm", "-o", "probe"], cwd=directory, check=True)
        result = run(["./probe"], directory)
        if result.returncode == 1 and "failed" in result.stderr:
            return "C check rejected"
    if result.returncode == 0:
        return "survived"
    raise RuntimeError(f"invalid experiment {filename} {result.stderr[-800:]}")


def campaign(model):
    results = []
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        for name in ["certificates.py", "discovery.py", "branch.h", "check.h", "control.h",
                     "test_branch.c", "test_em.c", "test_certificates.py", "test_discovery.py"]:
            shutil.copy(HERE / name, d)
        shutil.copy(model, d / "model.h")
        for target in ("certificates.py", "discovery.py", "branch.h", "control.h"):
            if test(d, target) != "survived":
                raise RuntimeError("baseline rejected " + target)
        for filename, description, old, new in mutation_list():
            path = d / filename
            original = path.read_text()
            if original.count(old) != 1 or old == new:
                raise RuntimeError("not a unique change: " + description)
            path.write_text(original.replace(old, new))
            outcome = test(d, filename)
            results.append([filename, description, outcome])
            if outcome == "survived":
                raise RuntimeError("surviving mutant: " + description)
            path.write_text(original)
    if len(results) < 30 or len({r[1] for r in results}) != len(results):
        raise RuntimeError("mutation inventory")
    return {"killed": len(results), "tested": len(results), "cases": results}


if __name__ == "__main__":
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    print(json.dumps(campaign(Path(sys.argv[1])), sort_keys=True))
