"""Tests for verge.gate_g4: lexer, frozen-definition pinning, and statement classification."""

from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "studies" / "gate_g4_semantic_classifier"))

from verge.gate_g4 import (  # noqa: E402
    CLEAN_NON_VACUOUS,
    FROZEN_DEF_DRIFT,
    FROZEN_DEF_MISSING,
    MISSING_TIGHTNESS_WITNESS,
    TRIVIAL_CONCLUSION,
    UNPROVEN_ESCAPE,
    VACUOUS_FALSE_HYP,
    WEAKENED_SPEC,
    GateG4Error,
    classify_theorem_tightness,
    freeze_definitions,
    gate_g4_check,
    main as gate_main,
    parse_module,
    strip_comments_and_strings,
    tokenize,
    verify_frozen_definitions,
)
import verify_gate_g4  # noqa: E402


def classes(text, **kw):
    report = classify_theorem_tightness(text, **kw)
    return report["class"], report["codes"]


class LexerTests(unittest.TestCase):
    def test_nested_block_comment_is_blanked(self):
        src = "/- a /- sorry -/ axiom -/ def x : Nat := 1\n"
        clean = strip_comments_and_strings(src)
        self.assertEqual(len(clean), len(src))
        self.assertNotIn("sorry", clean)
        self.assertNotIn("axiom", clean)
        self.assertEqual(tokenize(clean), ["def", "x", ":", "Nat", ":=", "1"])

    def test_line_comment_and_string(self):
        src = 'def s : String := "sorry -- /-" -- admit\n'
        self.assertEqual(tokenize(strip_comments_and_strings(src)), ["def", "s", ":", "String", ":=", '""'])

    def test_char_literal_and_primed_identifier(self):
        src = "def c : Char := '-'\ndef h' : Nat := 0\n"
        self.assertEqual(
            tokenize(strip_comments_and_strings(src)),
            ["def", "c", ":", "Char", ":=", "'", "'", "def", "h'", ":", "Nat", ":=", "0"],
        )

    def test_unterminated_inputs_raise(self):
        with self.assertRaises(GateG4Error):
            strip_comments_and_strings("/- open /- nested -/ never closed")
        with self.assertRaises(GateG4Error):
            strip_comments_and_strings('def s := "open')

    def test_operators_use_maximal_munch(self):
        self.assertEqual(tokenize("a<=b ∧ c:=d"), ["a", "<=", "b", "∧", "c", ":=", "d"])
        self.assertEqual(tokenize("a < = b"), ["a", "<", "=", "b"])

    def test_namespaces_qualify_names(self):
        mod = parse_module("namespace A\nnamespace B\ndef f := 1\nend B\ndef g := 2\nend A\ndef h := 3\n")
        names = [d.name for d in mod.declarations if d.kind == "def"]
        self.assertEqual(names, ["A.B.f", "A.g", "h"])


BASE = verify_gate_g4.BASE
PINS = ["G4Base.inBand", "G4Base.weight"]


class FrozenDefinitionTests(unittest.TestCase):
    def setUp(self):
        self.manifest = freeze_definitions(BASE, PINS)

    def test_manifest_is_deterministic(self):
        self.assertEqual(self.manifest, freeze_definitions(BASE, PINS))
        self.assertEqual(sorted(self.manifest["definitions"]), PINS)
        self.assertEqual(verify_frozen_definitions(BASE, self.manifest)["status"], "PASS")

    def test_formatting_only_edits_pass(self):
        for _, _, (old, new) in verify_gate_g4.FROZEN_REFORMATS:
            res = verify_frozen_definitions(BASE.replace(old, new), self.manifest)
            self.assertEqual(res["status"], "PASS", new)
        self.assertEqual(verify_frozen_definitions(verify_gate_g4.CONTROL_REFORMAT, self.manifest)["status"], "PASS")

    def test_every_weakening_is_killed(self):
        for fid, _, expected, (old, new) in verify_gate_g4.FROZEN_SWEEP:
            res = verify_frozen_definitions(BASE.replace(old, new), self.manifest)
            self.assertEqual(res["status"], "FAIL", fid)
            self.assertEqual({f["code"] for f in res["findings"]}, {expected}, fid)

    def test_modifier_and_kind_changes_drift(self):
        text = BASE.replace("def weight", "noncomputable def weight")
        self.assertEqual(verify_frozen_definitions(text, self.manifest)["checked"]["G4Base.weight"], FROZEN_DEF_DRIFT)
        text = BASE.replace("def weight", "abbrev weight")
        self.assertEqual(verify_frozen_definitions(text, self.manifest)["checked"]["G4Base.weight"], FROZEN_DEF_DRIFT)

    def test_renamed_namespace_is_missing(self):
        text = BASE.replace("G4Base", "G4Other")
        res = verify_frozen_definitions(text, self.manifest)
        self.assertEqual({f["code"] for f in res["findings"]}, {FROZEN_DEF_MISSING})

    def test_pin_errors(self):
        with self.assertRaises(GateG4Error):
            freeze_definitions(BASE, ["G4Base.absent"])
        with self.assertRaises(GateG4Error):
            freeze_definitions("def f := 1\ndef f := 2\n", ["f"])
        with self.assertRaises(GateG4Error):
            verify_frozen_definitions(BASE, {"schema": "other", "definitions": {}})


class ClassifierTests(unittest.TestCase):
    def test_pure_init_module_without_imports_is_clean(self):
        report = classify_theorem_tightness(BASE)
        self.assertEqual(report["imports"], [])
        self.assertEqual(report["status"], "PASS")
        self.assertEqual({t["class"] for t in report["theorems"]}, {CLEAN_NON_VACUOUS})

    def test_imports_do_not_change_the_verdict(self):
        with_import = "import Mathlib.Tactic\n" + BASE
        report = classify_theorem_tightness(with_import)
        self.assertEqual(report["imports"], ["Mathlib.Tactic"])
        self.assertEqual(report["class"], CLEAN_NON_VACUOUS)

    def test_vacuous_hypotheses(self):
        cases = [
            "theorem t (n : Nat) (h : False) : n = n + 0 := rfl",
            "theorem t (n : Nat) (h : n < 0) : n = 1 := by omega",
            "theorem t (n : Nat) (h : 0 > n) : n = 1 := by omega",
            "theorem t (n : Nat) (h : 0 = 1) : n = 2 := by omega",
            "theorem t (a : Nat) (h : a ≠ a) : a = 3 := absurd rfl h",
            "theorem t (P : Prop) (a : Nat) (h : P ∧ ¬ P) : a = 4 := absurd h.1 h.2",
            "theorem t (P : Prop) (a : Nat) (h : ¬P ∧ (P)) : a = 4 := absurd h.2 h.1",
            "theorem t : ∀ n : Nat, n < 0 → n = 5 := by omega",
            "theorem t (a : Nat) : ¬ (a = a) → a = 6 := fun h => absurd rfl h",
        ]
        for src in cases:
            self.assertEqual(classes(src), (VACUOUS_FALSE_HYP, [VACUOUS_FALSE_HYP]), src)

    def test_int_lt_zero_is_not_vacuous(self):
        self.assertEqual(classes("theorem t (n : Int) (h : n < 0) : n * n = n * n + 0 := by omega")[0], CLEAN_NON_VACUOUS)

    def test_trivial_conclusions(self):
        cases = [
            "theorem t (n : Nat) : True := trivial",
            "theorem t (x : Nat) (h : x ≤ 4) : x = x := rfl",
            "theorem t (P : Prop) : P → P := id",
            "theorem t (a b : Nat) (h : a ≤ b) : a ≤ b := h",
            "theorem t (a : Nat) : a ≤ a := Nat.le_refl a",
        ]
        for src in cases:
            self.assertEqual(classes(src), (TRIVIAL_CONCLUSION, [TRIVIAL_CONCLUSION]), src)
        report = classify_theorem_tightness(cases[1])
        self.assertEqual(report["theorems"][0]["unused_binders"], ["h"])

    def test_tightness_witness_pairing(self):
        bound = "theorem b (n : Nat) (h : n ≤ 2) : n + n ≤ 4 := by omega\n"
        self.assertEqual(classes(bound), (MISSING_TIGHTNESS_WITNESS, [MISSING_TIGHTNESS_WITNESS]))
        self.assertEqual(classes(bound, require_tightness_witness=False)[0], CLEAN_NON_VACUOUS)
        by_shape = bound + "theorem other : 2 + 2 = 4 := rfl\n"
        self.assertEqual(classes(by_shape)[0], CLEAN_NON_VACUOUS)
        by_name = bound + "theorem b_attained : ∃ n : Nat, n + n = 4 := ⟨2, rfl⟩\n"
        self.assertEqual(classes(by_name)[0], CLEAN_NON_VACUOUS)
        reflexive_only = bound + "theorem other : 4 = 4 := rfl\n"
        self.assertIn(MISSING_TIGHTNESS_WITNESS, classes(reflexive_only)[1])

    def test_escapes(self):
        cases = [
            "theorem t (n : Nat) : n + 0 = n := by sorry",
            "theorem t (n : Nat) : n + 0 = n := by\n  first | rfl | admit",
            "axiom ax (n : Nat) : n + 0 = n",
            "opaque secret : Nat",
            "unsafe def f (n : Nat) : Nat := n",
            "@[implemented_by f] def g (n : Nat) : Nat := n",
            "private axiom hidden : 1 = 2",
        ]
        for src in cases:
            self.assertEqual(classes(src)[0], UNPROVEN_ESCAPE, src)

    def test_escape_like_identifiers_are_clean(self):
        src = "def sorry_free (n : Nat) : Nat := n\ntheorem axiom_count (n : Nat) : sorry_free n = n := rfl\n"
        self.assertEqual(classes(src), (CLEAN_NON_VACUOUS, []))

    def test_weakened_spec_against_baseline(self):
        base = "theorem t (n : Nat) : n + 0 = n := rfl\ntheorem s (n : Nat) : n < n + 1 := by omega\ntheorem s_witness : 0 + 1 = 1 := rfl\n"
        self.assertEqual(classes(base, baseline_text=base), (CLEAN_NON_VACUOUS, []))
        to_true = base.replace("n + 0 = n := rfl", "True := trivial")
        self.assertEqual(classify_theorem_tightness(to_true, baseline_text=base)["class"], WEAKENED_SPEC)
        to_le = base.replace("n + 0 = n := rfl", "n + 0 ≤ n := by omega")
        report = classify_theorem_tightness(to_le, baseline_text=base, require_tightness_witness=False)
        self.assertEqual(report["codes"], [WEAKENED_SPEC])
        strict_to_weak = base.replace("n < n + 1", "n ≤ n + 1")
        self.assertEqual(classify_theorem_tightness(strict_to_weak, baseline_text=base)["codes"], [WEAKENED_SPEC])
        to_axiom = base.replace("theorem t (n : Nat) : n + 0 = n := rfl", "axiom t (n : Nat) : n + 0 = n")
        self.assertEqual(
            classify_theorem_tightness(to_axiom, baseline_text=base)["codes"], [UNPROVEN_ESCAPE, WEAKENED_SPEC]
        )
        removed = base.replace("theorem t (n : Nat) : n + 0 = n := rfl\n", "")
        self.assertEqual(classify_theorem_tightness(removed, baseline_text=base)["codes"], [WEAKENED_SPEC])

    def test_combined_gate_on_every_mutant(self):
        manifest = freeze_definitions(BASE, PINS)
        for mid, _, expected, text in verify_gate_g4.MUTANTS:
            report = gate_g4_check(text, manifest)
            self.assertEqual((report["status"], report["class"], report["codes"]), ("FAIL", expected, [expected]), mid)


class EntryPointTests(unittest.TestCase):
    def test_cli_freeze_and_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "Base.lean"
            lean.write_text(BASE, encoding="utf-8")
            buf = io.StringIO()
            with redirect_stdout(buf):
                self.assertEqual(gate_main(["freeze", str(lean)]), 0)
            manifest_path = Path(tmp) / "pins.json"
            manifest_path.write_text(buf.getvalue(), encoding="utf-8")
            with redirect_stdout(io.StringIO()):
                self.assertEqual(gate_main(["check", str(lean), "--manifest", str(manifest_path)]), 0)
            lean.write_text(BASE.replace("2 * n + 1", "2 * n + 2"), encoding="utf-8")
            out = io.StringIO()
            with redirect_stdout(out):
                self.assertEqual(gate_main(["check", str(lean), "--manifest", str(manifest_path)]), 1)
            self.assertEqual(json.loads(out.getvalue())["codes"], [FROZEN_DEF_DRIFT])
            with redirect_stderr(io.StringIO()):
                self.assertEqual(gate_main(["bogus"]), 2)

    def test_verifier_is_deterministic_and_clean(self):
        first = verify_gate_g4.run()
        second = verify_gate_g4.run()
        self.assertEqual(json.dumps(first, sort_keys=True), json.dumps(second, sort_keys=True))
        summary = first["summary"]
        self.assertEqual(summary["failures"], 0, summary["failure_messages"])
        self.assertEqual(summary["positive_pass"], "4/4")
        self.assertEqual(summary["mutant_kills"], "10/10")
        self.assertEqual(summary["mutant_kill_rate_percent"], 100)

    def test_committed_cert_matches(self):
        cert_path = REPO_ROOT / "studies" / "gate_g4_semantic_classifier" / verify_gate_g4.CERT_NAME
        committed = json.loads(cert_path.read_text(encoding="utf-8"))
        self.assertEqual(committed, verify_gate_g4.run())


if __name__ == "__main__":
    unittest.main()
