#!/usr/bin/env python3
"""Exercise Lake search paths and exclusions on compiled multi-module fixtures."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verge.lean_motif_scanner import main as scanner_main
from verge.lean_motif_scanner import scan_motifs, validate_report


def run():
    toolchain = os.environ.get("MOTIF_TEST_TOOLCHAIN", "leanprover/lean4:v4.36.0")
    with tempfile.TemporaryDirectory(prefix="motif-lake-test-") as tmp:
        base = Path(tmp)
        dep, project = base / "dep", base / "project"
        dep.mkdir()
        project.mkdir()
        for p in (dep, project):
            (p / "lean-toolchain").write_text(toolchain + "\n")
        (dep / "lakefile.toml").write_text('name = "Dep"\n[[lean_lib]]\nname = "Dep"\n')
        (dep / "Dep.lean").write_text('theorem dep : True := True.intro\n')
        (project / "lakefile.toml").write_text(
            'name = "Root"\n[[require]]\nname = "Dep"\npath = "../dep"\n[[lean_lib]]\nname = "Root"\n')
        extra = base / "extra"
        extra.mkdir()
        (extra / "lean-toolchain").write_text(toolchain + "\n")
        (extra / "External.lean").write_text('theorem external : True := True.intro\n')
        subprocess.run(["lean", "-o", str(extra / "External.olean"), str(extra / "External.lean")],
                       cwd=extra, check=True, stdout=subprocess.DEVNULL)
        (project / "Root").mkdir()
        (project / "Root/Keep.lean").write_text('import Dep\ntheorem keep : True := dep\n')
        (project / "Root/Skip.lean").write_text('import Dep\ntheorem skip : True := dep\n')
        (project / "Root.lean").write_text('import Root.Keep\nimport Root.Skip\n')
        subprocess.run(["lake", "build", "Root"], cwd=project, check=True, stdout=sys.stderr)
        (project / "Root/Keep.lean").write_text('import Dep\nimport External\ntheorem keep : True ∧ True := ⟨dep, external⟩\n')
        library = project / ".lake/build/lib/lean"
        build_env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(library), str(dep / ".lake/build/lib/lean"), str(extra)]))
        subprocess.run(["lean", "-o", str(library / "Root/Keep.olean"), "Root/Keep.lean"], cwd=project, env=build_env, check=True)
        subprocess.run(["lean", "-o", str(library / "Root.olean"), "Root.lean"], cwd=project, env=build_env, check=True)
        os.environ["LEAN_PATH"] = str(extra)
        exclusions = base / "exclude.txt"
        exclusions.write_text('# excluded source\nRoot/Skip.lean\n')
        report = scan_motifs([(project, "Root")], max_rounds=0, exclude_paths=exclusions)
        names = {d["name"] for d in report["declarations"]}
        if "keep" not in names or "skip" in names:
            raise RuntimeError(f"incorrect exclusion: {names}")
        if report["libraries"][0]["target_modules_count"] != 2:
            raise RuntimeError("excluded module still counted")
        exclusions.write_text('Root/Keep.lean\nRoot/Skip.lean\n')
        # Every theorem excluded: a clean zero-motif report, not a failure.
        empty = scan_motifs([(project, "Root")], max_rounds=0, exclude_paths=exclusions, use_lake_env=True)
        if empty["k_before"] != 0 or empty["k_after"] != 0 or empty["delta_k_total"] != 0:
            raise RuntimeError(f"zero-eligible report has non-zero K: {empty['k_before']} {empty['k_after']}")
        if empty["accepted_motifs"] != [] or empty["lemmas"] != [] or empty["declarations"] != []:
            raise RuntimeError("zero-eligible report is not empty")
        if empty.get("status") != "no_eligible_theorems":
            raise RuntimeError(f"zero-eligible report has no status: {empty.get('status')}")
        validate_report(empty)
        # the CLI exits 0 on the same scan
        rc = scanner_main([
            "--project", str(project), "--module", "Root", "--max-rounds", "0",
            "--exclude-paths", str(exclusions), "--use-lake-env",
        ])
        if rc != 0:
            raise RuntimeError(f"zero-eligible CLI scan exited {rc}")
    print(f"PASS {toolchain}")


if __name__ == "__main__":
    run()
