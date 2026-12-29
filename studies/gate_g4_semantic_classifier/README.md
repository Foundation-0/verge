# Gate G4: semantic-mutant classifier and frozen-definition pinning

Author: Ahraz Arifuddin

A Lean proof can compile and still prove much less than it claims. A definition can be
weakened while every theorem that uses it keeps compiling. A hypothesis can be
unsatisfiable. A conclusion can be `True`. A bound can be stated with nothing to show
that it is sharp. Gate G4 detects these cases from source text alone. It needs no Lean
toolchain or `lake build`, and it uses only the Python standard library.

The code is in `verge/gate_g4.py`. All three checks run on the same lexer, which blanks
out `--` comments, nested `/- -/` comments, string literals and char literals first. A
`sorry` inside a comment or string therefore never affects a verdict.

## Checks

**Frozen-definition pinning.** `freeze_definitions` reduces each named `def`, `abbrev`,
`structure` and `inductive` to its token sequence, without whitespace or comments, and
records the SHA-256 digest of that sequence. `verify_frozen_definitions` passes when the
only changes are to formatting or comments. Any token change is reported as
`FROZEN_DEF_DRIFT`, and a pinned name that has gone is reported as `FROZEN_DEF_MISSING`.

**Statement classification.** `classify_theorem_tightness` gives each `theorem` and
`lemma` exactly one class:

| Class | Trigger |
|---|---|
| `CLEAN_NON_VACUOUS` | no rule below fires |
| `VACUOUS_FALSE_HYP` | a hypothesis is `False`, a false literal comparison such as `0 = 1`, `n < 0` with `n : Nat`, `a ≠ a`, or `P ∧ ¬P` |
| `TRIVIAL_CONCLUSION` | the conclusion is `True`, `a = a`, `a ≤ a`, or repeats a hypothesis (`P → P`) |
| `WEAKENED_SPEC` | compared with a baseline file: the theorem was removed, turned into an `axiom`, or weakened from `=` to a bound, from `<` to `≤`, or to a trivial statement |
| `MISSING_TIGHTNESS_WITNESS` | the conclusion is a `≤ < ≥ >` bound and the module has no equality witness for it |
| `UNPROVEN_ESCAPE` | `sorry`, `admit`, `axiom`, `opaque`, `unsafe` or `implemented_by` appears outside comments and strings |

A bound has a witness when another theorem's conclusion is a non-reflexive equality,
possibly under `∃`, and either that theorem is named `<bound>_sharp`, `_tight`,
`_attained`, `_witness` or `_eq`, or one side of its equality matches the bound value
token for token. Imports are recorded but never judged. A Pure-Init file with no imports
is classified on its content alone.

`gate_g4_check` combines both checks into one verdict. The command-line form is:

```
python3 -m verge.gate_g4 freeze Defs.lean > pins.json
python3 -m verge.gate_g4 check Defs.lean --manifest pins.json [--baseline Old.lean] [--no-witness]
```

## Benchmark

`verify_gate_g4.py` builds every fixture in memory from one clean base module and writes
`GATE_G4_CLASSIFIER_CERT.json`. The file has sorted keys and no timestamps.

- 4 clean controls: a Pure-Init module with no imports, nested comment and string traps
  around `sorry`/`axiom`, a whitespace and comment reformat of both pinned definitions,
  and a module whose `≥` and `<` bounds each have a witness. Result: 4/4 pass, with 0
  false positives.
- 10 semantic mutants, each in its own copy of the base module: a constant tamper,
  a predicate replaced by `True`, a deleted definition, a `False` hypothesis, `n < 0` on
  `Nat`, a `True` conclusion, `x = x` with an unused hypothesis, a bound with no
  witness, a `sorry` hidden in a `first | omega | sorry` combinator, and an added `axiom`.
  Result: 10/10 killed. Each module reports exactly the expected class and nothing else.
- Frozen-definition sweep: `≤` to `<`, `2` to `1`, `+` to `-`, a dropped conjunct, a
  body replaced by `True`, a deleted def, and a binder type change are all caught. Three
  formatting-only edits keep every digest unchanged.

Every fixture except the deleted-definition mutant also elaborates under plain
`lean` 4.37.0. Lean accepts those mutants without complaint, which is why this gate is
needed.

## Reproduce

```
python3 -I -B   studies/gate_g4_semantic_classifier/verify_gate_g4.py
python3 -I -O -B studies/gate_g4_semantic_classifier/verify_gate_g4.py
python3 -I -B -W error studies/gate_g4_semantic_classifier/verify_gate_g4.py
python3 -B tests/test_gate_g4_classifier.py
cd studies/gate_g4_semantic_classifier && sha256sum -c SHA256SUMS
```

All three interpreter modes print `failures=0` and write byte-identical certificates.

## Limits

The rules are syntactic. They catch the common ways a statement silently stops saying
anything, but they do not replace the Lean kernel or the proof-term axiom audit in
`verge/lean_axiom_auditor.py`. A hypothesis that is contradictory only after unfolding
definitions is not detected. Witness pairing matches tokens, not meaning.
