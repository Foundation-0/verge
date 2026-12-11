# M9 v2: kernel-certified transitive axiom pruning

Status: measurement with per-instance kernel certification. No claim in this document is
labelled PROVEN. Every number below is printed by `results/m9-v2-axiom-pruning/verify.py`
or by `tests/test_lean_axiom_pruner.py`.

## 1. What was built

`verge/lean_axiom_pruner.py` generates a Lean metaprogram, runs it with
`LEAN_NUM_THREADS=1 lake env lean` against a compiled Lake project (nothing is written into the
project), and parses one JSON line. For every *proof constant* of the selected modules (a
theorem, or a definition whose type is a proposition, such as the auxiliary constants Lean
generates for structurally recursive proofs) with a non-empty axiom set, a sequence of passes
rewrites the proof term `v` of `T : ty := v` into a candidate `v'`.

A candidate counts only if

1. the Lean kernel accepts the new declaration `T' : ty := v'` (identical statement and universe
   parameters; the kernel is called directly, so a failure cannot be recorded as an axiom), and
2. `Lean.collectAxioms T'` is a strict subset of `Lean.collectAxioms T`.

The passes, in the order in which they are tried on each proof constant:

| pass | what it does |
|------|--------------|
| P0 | dead-code elimination: unused `let`/`have` bindings and beta-redexes with an unused bound variable, to a fixed point |
| P1 | replaces helper theorems *of the target modules* by their already certified improved proofs (dependency order) |
| P1X | the same for helpers *outside* the target modules, which are processed on demand |
| P2 | `Classical.X` to `Decidable.X` for every pair of that shape present in the environment, and `Classical.propDecidable p` to a synthesized instance, when the synthesized `Decidable` instance does not mention `Classical.propDecidable` |
| P3 | replaces a referenced theorem by another theorem with a syntactically equal statement and a strictly smaller axiom set; candidates are restricted to the transitive import closure of the root module and must be visible from the rewritten theorem (strictly imported module, or earlier position in the same file) |
| P4 | propext elimination: a step that transports a proof along an equality of propositions obtained from `propext` is rebuilt from `Iff` congruence lemmas; lemmas stated as equalities of propositions get a kernel-checked `Iff` *companion* that is used in their place |

P4 is not attempted when the statement of the theorem is itself an equality of propositions, or
when the constants in the statement already carry propext; such theorems are counted, not
rewritten.

The report per proof constant contains: axiom set before and after, the passes whose rewrites
were kept, the passes at which the axiom set strictly dropped, kernel rejections, the
constant-level `substitutions` made by the kept rewrites (for P2 the classical constant and its
decidable replacement, for P3 the replaced theorem and the alternative, for P1/P1X the helper
whose improved proof was used), a *blame* list (for each remaining axiom, the constants
referenced directly by the final proof term that carry it, tagged local or external), and
`dead_after_dce` (hypotheses that are unused after dead-code elimination but were used before).
The substitutions are suggestions at the level of constants; the rewrites of P0 and P4 change
the shape of the proof term and are not summarised that way.

## 2. Claims

**C1 (VERIFIED, per instance).** For each name listed under `certified_reductions` of a target
in `certificate.json`, a proof term of the *same statement* exists that the Lean kernel of
toolchain `leanprover/lean4:v4.36.0` accepts and whose axiom set is the recorded strict subset of
the original one. Counts:

| target | proof constants | theorems | Prop-typed definitions | with axioms | certified reductions | of these: theorems | of these: with a source range | became axiom-free | still with axioms |
|---|---|---|---|---|---|---|---|---|---|
| `Init.Data.Nat` | 2648 | 2323 | 325 | 1917 | 946 | 913 | 841 | 602 | 1315 |
| `Init.Data.List` | 5842 | 5234 | 608 | 4300 | 1647 | 1558 | 1355 | 1174 | 3126 |
| `VergeCore` | 129 | 111 | 18 | 3 | 0 | 0 | 0 | 0 | 3 |

Evidence: `verify.py` (Part B) re-runs the construction with the kernel in the loop and requires
the regenerated certificate to equal the committed one. The proof terms themselves are not
stored; they are rebuilt on every run.

**C2 (VERIFIED).** Number of proof constants at which each pass produced a strict drop of the
axiom set (a proof constant can appear under two passes):

| target | P0 | P1 | P1X | P2 | P3 | P4 |
|---|---|---|---|---|---|---|
| `Init.Data.Nat` | 0 | 620 | 4 | 34 | 3 | 285 |
| `Init.Data.List` | 1 | 537 | 79 | 10 | 0 | 1029 |

The P1 and P1X drops are downstream of the other passes: a theorem improves under P1 because a
helper was improved earlier. With P4 switched off (same targets, same other passes) the totals
are 150 certified reductions for `Init.Data.Nat` (8 axiom-free) and 98 for `Init.Data.List`
(0 axiom-free).

**C3 (VERIFIED).** `VergeCore` is a null result: 86 proof constants have a source range, none of
them has an axiom, and no reduction is reported. The 3 proof constants with axioms are
compiler-generated, their statements are equalities of propositions, and they are left
unchanged.

**C4 (VERIFIED on planted fixtures).** In `tests/test_lean_axiom_pruner.py`, 41 planted theorems
are checked against exact expected axiom sets: 26 must be reduced to the empty axiom set with the
responsible pass as planted (P0: 3, P1: 2, P2: 6, P3: 1, P4: 14) and 15 must be reported
unchanged. The unchanged ones include excluded middle for an arbitrary proposition, a statement
that is an equality of propositions, an axiom-free theorem, a theorem using a user-declared
axiom, and an `omega` proof (see section 4).

**C5 (VERIFIED, the gates can fail).**

- A deliberately wrong rewrite rule (test-only switch) produces 9 candidates that each claim an
  empty axiom set. The kernel rejects all 9 and the run reports 0 reductions.
- A naturally wrong candidate: when the *statement* mentions `Classical.propDecidable`, the P2
  rewrite changes the type of the proof; the kernel rejects it (1 rejection in the main fixture
  run) and the theorem is reported unchanged.
- When the only `Decidable` instance found for a proposition is `Classical.propDecidable`, P2
  does not fire; a second theorem in the same fixture, with a real instance, is reduced.
- With the scope restriction of P3 switched off (test-only switch) the two scope fixtures (a
  same-statement theorem declared later in the file; a same-statement theorem that exists only
  in a module outside the import closure of the fixture) *are* reduced, and the recorded
  substitution for the second one names a theorem outside the fixture; with the restriction on
  they are not reduced.
- `verify.py` feeds tampered certificates to its own checker (inflated total; a recorded
  reduction that is not a strict subset; a removed name; a fabricated reduction in the null
  target) and requires each to be rejected.

**C6 (VERIFIED).** In the three measured targets the kernel rejected 0 candidates and 0 accepted
candidates were discarded for enlarging the axiom set; in the two runs without P4 the kernel
rejected 0 candidates as well. This is a statement about the rewriting rules on this corpus, not
a soundness argument: soundness of what is reported rests on the two conditions of section 1
only.

**C7 (CONJECTURE).** The improved proofs can be turned into source-level changes of the
libraries. Not attempted: the tool produces kernel terms, not source text, and many reductions
depend on generated auxiliary lemmas (section 3).

## 3. What the check shows and what it does not show

It shows: for each certified reduction, a kernel-checked proof of the same statement with the
smaller axiom set exists in the environment built by the runner.

It does not show:

- that the remaining axioms are necessary. No lower bound of any kind is claimed;
- that an axiom is essential where no reduction was found. "No reduction found" only means that
  these passes, with these rules, did not find one;
- that the reduction can be made by editing only the theorem in question. The new proof of a
  theorem may refer to generated improved versions of its helpers (P1, and P1X for helpers
  outside the target modules: 476 such external helpers were improved while processing
  `Init.Data.Nat`, 697 for `Init.Data.List`) and to generated `Iff` companions of lemmas stated
  as equalities of propositions (474 and 891 companions were built). These exist only in the
  runner's environment;
- that a P3 replacement can be written in source. Visibility is approximated by the import
  closure recorded in the compiled module headers plus declaration positions; private
  declarations and the visibility rules of the module system are not modelled;
- anything independent of the Lean kernel and of `Lean.collectAxioms`. The trust base is the
  kernel of the pinned toolchain, `Lean.collectAxioms`, the driver code that adds the
  declaration and compares the two axiom sets, and the Python post-processing. No external
  checker was used and the proof terms are not exported.

Counting conventions that matter for reading the tables: "proof constants" includes
compiler-generated auxiliary constants (the column "with a source range" counts those that
have a declaration range). A theorem and its generated `_simp` variants are counted separately.

## 4. Negative results and limits

**Most axiom-carrying proof constants are not reduced.** 1315 of 1917 (`Init.Data.Nat`) and
3126 of 4300 (`Init.Data.List`) still carry at least one axiom after all passes. Remaining
occurrences after pruning:

| target | propext | Quot.sound | Classical.choice |
|---|---|---|---|
| `Init.Data.Nat` | 1103 | 1031 | 41 |
| `Init.Data.List` | 2803 | 2049 | 328 |

**Statements that carry propext.** For 591 (`Init.Data.Nat`) and 1613 (`Init.Data.List`) of the
proof constants that still carry propext, P4 was not attempted because of the statement: the
statement is an equality of propositions (319 and 847 proof constants of the targets have such a
statement) or its constants already carry propext through definitions (299 and 807). The tool
does not rewrite definitions, so these are out of reach by design.

**Where the Iff translation gives up.** At each rewriting site where P4 gives up it records a
key. Totals: 140 give-ups with 78 distinct keys (`Init.Data.Nat`), 1216 with 441 distinct keys
(`Init.Data.List`). By class:

| class | meaning | `Init.Data.Nat` | `Init.Data.List` |
|---|---|---|---|
| `data-eq` | the propext-carrying equality is used to rewrite inside a non-propositional term (the key names the constant through which propext entered) | 93 | 910 |
| `eq-proof` | no translation rule and no companion for the head constant of the equality proof | 29 | 298 |
| `ctx` | no `Iff` congruence rule for the head symbol of the rewriting context | 18 | 8 |

Most frequent keys, `Init.Data.Nat`: `ctx:Eq` 18, `data-eq:Nat.Internal.Linear.Poly.isZero` 7,
`eq-proof:Nat.Simproc.add_eq_le` 6. `Init.Data.List`:
`data-eq:List.getElem_eraseIdx._proof_2` 78, `data-eq:List.getElem_eraseIdx._proof_5` 78,
`data-eq:List.instGetElem?NatLtLength` 40, `data-eq:List.instDecidableMemOfLawfulBEq` 36,
`eq-proof:forall_eq_or_imp._simp_1` 29. The certificate stores the most frequent keys per
target (capped), together with the total and the number of distinct keys. The dominant class is
`data-eq`: an equality of propositions used inside data (for
example inside the bound proof of an indexing expression, or inside a `Decidable` instance)
cannot be replaced by an `Iff`, and this method has nothing to offer there.

Companions: for 65 (`Init.Data.Nat` run) and 216 (`Init.Data.List` run) lemmas stated as
equalities of propositions the translated `Iff` version was accepted by the kernel but still
carries propext, so it is not used.

**Decision-procedure support lemmas.** The constants most often blamed for remaining propext in
`Init.Data.Nat` are support lemmas of the linear-arithmetic procedure:
`Lean.Omega.Constraint.not_sat'_of_isImpossible` (243 proof constants refer to it directly),
`Lean.Omega.Constraint.isImpossible` (242), `Lean.Omega.LinearCombo.coordinate_eval_0` (204).
`propext` itself is referenced directly by the final term of 216 proof constants there, and of
856 in `Init.Data.List`, where `eq_self` (510) and `Lean.Omega.Constraint.isImpossible` (369)
follow. The fixture `omega_limit` pins this limit in the test: its axiom set stays
`[Quot.sound, propext]`. (Observed once during development and not re-checked by `verify.py`:
`Lean.Omega.Constraint.isImpossible` is a definition whose generated matcher carries propext,
which would make every statement mentioning it a statement-level case.)

**Classical reasoning.** P2 fired on 34 and 10 proof constants. It only knows the
`Classical.X`/`Decidable.X` pairs with equal names that exist in the environment (15 in the
fixture environment) and `Classical.propDecidable`; classical reasoning that enters through
other constants is not touched.

**P0 and P3 contribute almost nothing on this corpus** (1 and 3 strict drops in total). Dead
code that pulls axioms is rare in the measured library modules.

**Quot.sound is not targeted.** It disappears only as a side effect, when a rewriting step under
a binder that went through function extensionality is rebuilt from an `Iff` congruence.

## 5. Open obligations

- Emit source-level patches (or at least exported proof terms checkable by an independent
  checker) instead of terms that live in the runner's environment.
- Rewrite definitions, so that statement-level propext (matchers, instances, recursion
  compiled through well-founded definitions) can be addressed; all statement-level cases are
  currently skipped.
- Translation rules for the remaining `eq-proof` keys and for the support lemmas of the
  linear-arithmetic procedure.
- Model declaration visibility exactly for P3.
- Measure more of the library than the two prefixes; nothing is claimed about other modules.
- The measured numbers are specific to the pinned toolchain and will change with it.

## 6. Prior art

No literature search was performed for this result. Replacing classical lemmas by their
decidable counterparts and avoiding `propext` by reasoning with `Iff` are standard manual
practices among users of the proof assistant; whether automated tools of this kind already
exist was not investigated, and no claim of priority is made.

## 7. Reproduction

```
python3 -I -B tests/test_lean_axiom_pruner.py
python3 -I -B results/m9-v2-axiom-pruning/verify.py
python3 -I -B results/m9-v2-axiom-pruning/verify.py --no-lean   # certificate checks only
python3 -I -B results/m9-v2-axiom-pruning/verify.py --write     # regenerate certificate.json
```

`verify.py` re-runs the measurement when `lake` is on `PATH` and `lean/` is built, and otherwise
states in its output field `lean_measurement` that the certificate was not re-measured.
