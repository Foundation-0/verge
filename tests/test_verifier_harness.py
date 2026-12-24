#!/usr/bin/env python3
"""Negative controls for the checks in tests/test_verge_independent.py that are not suite-specific.

Each control plants one defect in a temporary copy (of lean/, of the Python tree, or of a
certificate) and requires the corresponding check to reject it; each acceptance control
requires a harmless variant to pass. Nothing in the repository is modified.
"""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
from typing import Any, Callable

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tests"))

import test_verge_independent as tvi  # noqa: E402


class ControlFailure(RuntimeError):
    """Raised when a control does not behave as required (never stripped under -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ControlFailure(msg)


def rejected(fn: Callable[[], Any], expect: str) -> str:
    """Run fn; require a VerificationError whose message contains `expect`."""
    try:
        fn()
    except tvi.VerificationError as exc:
        msg = str(exc)
        require(expect in msg, f"rejected for the wrong reason: {msg!r} (expected {expect!r})")
        return "rejected"
    raise ControlFailure(f"not rejected (expected an error containing {expect!r})")


def accepted(fn: Callable[[], Any]) -> str:
    fn()
    return "accepted"


# ----------------------------------------------------------------------------- certificate parsing

def certificate_parsing_controls() -> dict[str, str]:
    out: dict[str, str] = {}
    for token in ("NaN", "Infinity", "-Infinity"):
        raw = ('{"schema_version": "x", "v": %s}' % token).encode("utf-8")
        out[f"constant_{token}"] = rejected(lambda raw=raw: tvi.parse_certificate(raw), "Non-finite constant")
    out["float_1.5"] = rejected(lambda: tvi.parse_certificate(b'{"v": 1.5}'), "Float literal forbidden")
    out["rational_string"] = accepted(lambda: tvi.parse_certificate(b'{"v": "7/3", "w": 12}'))
    return out


# ----------------------------------------------------------------------------- Lean text scan

LEAN_PLANTS = {
    "private_axiom": ("private axiom planted_axiom : False\n", "'axiom'"),
    "simp_inside_first": (
        "private theorem planted_simp (n : Nat) : n + 0 = n := by\n  first | simp | rfl\n",
        "'simp'",
    ),
    "omega_inside_first": (
        "private theorem planted_omega (n : Nat) (h : n < 3) : n < 5 := by\n"
        "  first | omega | exact Nat.lt_trans h (by decide)\n",
        "'omega'",
    ),
    "skip_kernel_tc": (
        "set_option debug.skipKernelTC true in\nprivate theorem planted_t : True := trivial\n",
        "'skipKernelTC'",
    ),
    "sorry_after_have": (
        "private theorem planted_sorry : 1 = 1 := by\n  have h : True := trivial\n  exact sorry\n",
        "'sorry'",
    ),
    "import_outside_core": ("import Lean.Elab.Command\n", "Import outside VergeCore"),
}

LEAN_HARMLESS = {
    "token_in_line_comment": "-- simp, omega and axiom are mentioned in this comment only\n",
    "token_in_nested_block_comment": "/- outer /- inner: sorry -/ still a comment: axiom -/\n",
    "token_in_docstring": "/-- Docstring that says simp. -/\nprivate theorem planted_doc : True := trivial\n",
    "token_in_string": 'private def planted_str : String := "simp -- omega"\n',
    "identifier_containing_token": "private theorem simp_lemma_name_is_fine : True := trivial\n",
}


def _lean_copy(tmp: Path) -> Path:
    dst = tmp / "lean"
    shutil.copytree(REPO_ROOT / "lean", dst, ignore=shutil.ignore_patterns(".lake", "build"))
    return dst


def lean_scan_controls() -> dict[str, str]:
    out: dict[str, str] = {}
    target = Path("VergeCore") / "ZeroDistortion.lean"
    with tempfile.TemporaryDirectory(prefix="verge_harness_lean_") as tmp_dir:
        base = _lean_copy(Path(tmp_dir))
        original = (base / target).read_text(encoding="utf-8")
        out["unchanged_copy"] = accepted(lambda: tvi.verify_lean_tree_hygiene(base))
        for name, (text, expect) in sorted(LEAN_PLANTS.items()):
            (base / target).write_text(original + "\n" + text, encoding="utf-8")
            out[name] = rejected(lambda: tvi.verify_lean_tree_hygiene(base), expect)
        for name, text in sorted(LEAN_HARMLESS.items()):
            (base / target).write_text(original + "\n" + text, encoding="utf-8")
            out[name] = accepted(lambda: tvi.verify_lean_tree_hygiene(base))
        (base / target).write_text(original + "\n/- unterminated comment\n", encoding="utf-8")
        out["unterminated_block_comment"] = rejected(
            lambda: tvi.verify_lean_tree_hygiene(base), "Unterminated Lean block comment"
        )
    return out


# ----------------------------------------------------------------------------- Python scan

PY_PLANTS = {
    "float_call_in_exact_engine": ("verge/lakatos.py", "\n_planted = float(1)\n", "float() call forbidden"),
    "complex_call_in_verifier": (
        "tests/test_verge_independent.py",
        "\n_planted = complex(1, 2)\n",
        "complex() call forbidden",
    ),
    "random_import_in_exact_engine": ("verge/ef_compression.py", "\nimport random\n", "Import of random"),
    "numpy_from_import_in_exact_engine": (
        "verge/reverse_math.py",
        "\nfrom numpy import linalg\n",
        "Import from numpy",
    ),
    "float_literal_in_subdirectory": ("verge/planted_sub/mod.py", "X = 0.5\n", "Float literal forbidden"),
    "bare_assert_in_numeric_module": ("verge/gram.py", "\nassert True\n", "Bare assert forbidden"),
}

PY_HARMLESS = {
    "float_call_in_numeric_module": ("verge/gram.py", "\n_planted = float(1)\n"),
    "int_division_in_exact_engine": ("verge/lakatos.py", "\n_planted = 7 // 2\n"),
}


def _python_copy(tmp: Path) -> Path:
    root = tmp / "repo"
    for top in ("verge", "tests"):
        shutil.copytree(REPO_ROOT / top, root / top, ignore=shutil.ignore_patterns("__pycache__"))
    return root


def python_scan_controls() -> dict[str, str]:
    out: dict[str, str] = {}
    with tempfile.TemporaryDirectory(prefix="verge_harness_py_") as tmp_dir:
        root = _python_copy(Path(tmp_dir))
        out["unchanged_copy"] = accepted(lambda: tvi.verify_python_ast_hygiene(root))
        cases = [(n, rel, text, expect) for n, (rel, text, expect) in sorted(PY_PLANTS.items())]
        cases += [(n, rel, text, None) for n, (rel, text) in sorted(PY_HARMLESS.items())]
        for name, rel, text, expect in cases:
            path = root / rel
            existed = path.exists()
            before = path.read_text(encoding="utf-8") if existed else ""
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(before + text, encoding="utf-8")
            if expect is None:
                out[name] = accepted(lambda: tvi.verify_python_ast_hygiene(root))
            else:
                out[name] = rejected(lambda: tvi.verify_python_ast_hygiene(root), expect)
            if existed:
                path.write_text(before, encoding="utf-8")
            else:
                path.unlink()
        out["exact_file_missing"] = rejected(
            lambda: (root / "verge" / "exact.py").unlink() or tvi.verify_python_ast_hygiene(root),
            "Exact-Q Stage-1 file missing",
        )
    return out


# ----------------------------------------------------------------------------- engine invocation

FAKE_CLI_SEED_DEPENDENT = '''import json, sys
out = sys.argv[sys.argv.index("--out") + 1]
with open(out, "w", encoding="utf-8") as fh:
    fh.write(json.dumps({"order": list({"a%d" % i for i in range(40)})}))
'''

FAKE_CLI_FLAG_DEPENDENT = '''import json, sys
out = sys.argv[sys.argv.index("--out") + 1]
with open(out, "w", encoding="utf-8") as fh:
    fh.write(json.dumps({"optimize": sys.flags.optimize, "warnoptions": sys.warnoptions}, sort_keys=True))
'''

FAKE_CLI_FAILS = '''import sys
sys.exit(3)
'''


def _fake_repo(tmp: Path, cli_src: str) -> Path:
    root = tmp / "fake"
    (root / "verge").mkdir(parents=True)
    (root / "verge" / "__init__.py").write_text("", encoding="utf-8")
    (root / "verge" / "cli.py").write_text(cli_src, encoding="utf-8")
    return root


def engine_controls() -> dict[str, Any]:
    out: dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="verge_harness_eng_") as tmp_dir:
        tmp = Path(tmp_dir)
        root = _fake_repo(tmp / "a", FAKE_CLI_SEED_DEPENDENT)
        out["hash_seed_dependent_engine"] = rejected(
            lambda: tvi.generate_certificate_bytes(root), "Certificate bytes differ between PYTHONHASHSEED"
        )
        root = _fake_repo(tmp / "b", FAKE_CLI_FAILS)
        out["failing_engine"] = rejected(lambda: tvi.generate_certificate_bytes(root), "verge.cli failed (rc=3")
        root = _fake_repo(tmp / "c", FAKE_CLI_FLAG_DEPENDENT)
        seen = json.loads(tvi.generate_certificate_bytes(root).decode("utf-8"))
    # The engine must see this interpreter's -O level and -W options. The values differ between
    # the three CI modes, so they are compared here and not printed.
    require(seen["optimize"] == sys.flags.optimize, f"engine optimize {seen['optimize']} != {sys.flags.optimize}")
    require(seen["warnoptions"] == list(sys.warnoptions), f"engine warnoptions {seen['warnoptions']}")
    out["engine_inherits_optimize_and_warning_flags"] = True
    return out


def main() -> int:
    summary = {
        "certificate_parsing": certificate_parsing_controls(),
        "lean_scan": lean_scan_controls(),
        "python_scan": python_scan_controls(),
        "engine": engine_controls(),
    }
    counts = {"rejected": 0, "accepted": 0}
    for group in summary.values():
        for v in group.values():
            if v in counts:
                counts[v] += 1
    summary["counts"] = counts
    summary["verdict"] = "PASS"
    print(json.dumps(summary, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ControlFailure as exc:
        print(f"CONTROL_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
