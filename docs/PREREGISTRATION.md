# Verge Pre-Registration: Five-Layer Retrodictive Decomposition of Mathematics (`M1–M16`)

Current theorem-proving stacks treat conjecture generation, proof search, counterexample synthesis, library factoring, and axiom minimisation as separate pipelines connected by prose and heuristics. Standing in a future where mathematics runs as an exact formal discovery engine — where conjectures sharpen themselves against counterexamples, libraries factor out new abstractions by measurable proof compression, and every theorem ships with its minimal axiom footprint — makes those separations look accidental rather than structural.

This document records the five-layer recursive decomposition that motivates Verge, the exact operators (`M1–M16`) extracted at each layer before hitting physical and logical bedrock, the four destructive-interference gates (`DI-1..DI-4`), and the Stage-1 and Stage-2 falsification criteria.

## Honest Prior-Art & Scope Baseline

None of the underlying classical pillars are claimed as new inventions here:

- **Tarski-style / constructive quantifier elimination, CAD, and rational SOS/LDL^T** are established exact decision procedures for real algebraic subsets (`N0`).
- **Extended-Frege proof compression**, Tseitin/extension variables, and proof-size separation relative to unfactored Frege systems belong to classical proof complexity (Cook–Reckhow, Krajíček, `N0`).
- **Reverse mathematics** (Friedman, Simpson) and proof-term dependency tracking are established logical foundations (`N0`).
- **Executable counterexample-guided refinement** (`M13`), **$\Delta K$-gated symmetry-quotient definition synthesis** (`M2 + M3 + M16`), and **kernel-enforced axiom-inflation guards (`DI-1`) coupled to live Lean 4 `.olean` auditing (`M9`)** are constructive engineering unifications (`N1` where newly braided and machine-checked) whose claims are bounded strictly to what the exact oracles verify.

---

## Layer-by-Layer Recursive Peeling (`M1–M16`)

Each layer asks why the layer above still wastes work, strips domain labels to exact mathematical operators, and stops only when marginal buildable yield drops to zero at formal bedrock.

### Layer 1 — Immediate Bottlenecks (`8` Operators: `M1–M8`)

| ID | Operator | Exact Mathematical Target | Failure Mode It Removes |
|---|---|---|---|
| **`M1`** | Semantic Proof-State Hashing | Quotient proof goals modulo $\alpha$-equivalence, commutativity/associativity canonical forms, and hypothesis order | Re-proving identical subgoals disguised by variable renaming |
| **`M2`** | Symmetry-Quotient Normalization | Project families invariant under group $G$ (e.g. $S_N$, $O(d)$) onto minimal invariant generators before proof search | Paying $O(N^k)$ coordinate expansion on symmetric statements |
| **`M3`** | Extended-Frege Definition Synthesis ($\Delta K$) | Admit a new definition bank $D$ iff total proof + definition size strictly shrinks: $\Delta K(D; \mathcal{T}) = K_{\mathrm{Frege}}(\mathcal{T}) - (K_{\mathrm{def}}(D) + K_{\mathrm{EF}}(\mathcal{T} \mid D)) > 0$ | Ad-hoc abstraction bloat that adds vocabulary without shortening proofs |
| **`M4`** | Exact-$\mathbb{Q}$ Rational Certificate Bridge | Emit zero-float rational witnesses (SOS decompositions, Farkas duals, primitive integer rays) directly checkable in integer arithmetic | Floating-point solver outputs that cannot cross a formal kernel boundary |
| **`M5`** | Multi-Mode Adversarial Counterexample Synthesis | Extract a rank-expanding set of independent violating witnesses rather than a single first-pivot mode | Local-mode trapping where repairing one direction leaves orthogonal failure modes untouched |
| **`M6`** | Proof-Carrying Rewrite Planning | Compose verified rewrite lemmas via typed DAG transitions rather than untyped string rewriting | Unsound heuristic simplification steps |
| **`M7`** | Hierarchical Lemma Dependency Indexing | Index theorems by structural invariant signature and exact operator pattern rather than naming conventions | Rediscovering identical lemmas across disconnected libraries |
| **`M8`** | Compositional Boundary Stitching | Glue local exact certificates across piecewise or stratified domains via exact matching conditions | Global solver blowup on structured multi-block systems |

*Note added 2026-12-19 (issue #4, F-lakatos-13).* In Suite A, `exact_psd_or_refute_all` returns one witness per negative diagonal entry left after eliminating positive pivots (or, if there is none, one per non-zero off-diagonal entry of the remaining block). This is not a complete or independent set of violating directions: `[[0,1,0],[1,0,0],[0,0,-1]]` (two negative eigenvalues) gets one witness and `[[-1,5],[5,-1]]` (one negative eigenvalue) gets two. The `M5` row above is the design goal, not a description of this function.

### Layer 2 — Structural Unifications (`5` Operators: `M9–M13`)

Asking why `M1–M8` still operate as separate passes collapses them into five deeper operators:

| ID | Operator | Exact Mathematical Target | What It Unifies |
|---|---|---|---|
| **`M9`** | Proof-Term Minimisation / Automatic Reverse-Math | Given proof term $p : T$ under ambient axioms $\Gamma$, extract minimal footprint $T_{\min}(p) \subseteq \Gamma$, strip dead hypotheses (`!hasLooseBVar 0`), and verify drop-one sharpness | Removes hidden `propext`/`Classical.choice` bloat and over-strong premises |
| **`M10`** | Functorial Structure Transport | Transport verified theorems across structure-preserving equivalences without re-deriving proof bodies | Eliminates duplicated proofs across isomorphic representations |
| **`M11`** | Stratification & Singularity Isolation | Separate generic smooth strata from lower-dimensional boundary/degenerate loci where `0/0` or rank drops occur | Prevents brittle global hypotheses from collapsing at measure-zero boundaries |
| **`M12`** | Certified Approximation-to-Exact Lifting | Lift bounded-precision numerical candidates via exact rational reconstruction + kernel residual check (`0/1` exact equality) | Turns fast numerical discovery into zero-gap formal certificates |
| **`M13`** | Executable Lakatos Loop (`Prove \|\| Refute \|\| Tighten`) | Run prover and multi-mode refuter concurrently on parametric conjecture $P(\alpha)$; lift refuting rays into canonical RREF subspace $V$, compute exact subspace determinant boundary $\alpha_{\mathrm{next}}$, and iterate to exact sharp threshold $\alpha^*$ | Unifies proof search, counterexample generation, and conjecture revision into one exact loop |

*Note added 2026-12-19 (issue #4, F-lakatos-3, F-lakatos-8, F-lakatos-9).* `run_lakatos_loop` now requires $A$ to be positive semidefinite and refuses other input: for indefinite $A$ the PSD set can be a bounded interval and the determinant step returned its upper end. It ends with an exact $\alpha^*$ only when $\alpha^*$ is rational and only with a sharpness vector ($v^\top M(\alpha^*) v = 0$, $v^\top A v > 0$); otherwise it reports `PSD_AT_START`, `THRESHOLD_NOT_RATIONAL` (with a bracket), `INFEASIBLE`, `BIT_CAP_REACHED` or `MAX_STEPS_REACHED`.

### Layer 3 — Physical & Information-Theoretic Compression (`3` Operators: `M14–M16`)

Asking why `M9–M13` still face search and verification cost exposes the fundamental cost geometry of proof objects:

| ID | Operator | Exact Mathematical Target | Bedrock Boundary |
|---|---|---|---|
| **`M14`** | Zero-Distortion Rate-Distortion Proof Frontier | Soundness imposes a strict zero-distortion constraint ($D = 0$): compression is admissible only along the Pareto frontier that leaves truth value and kernel checkability invariant | Distinguishes lossless mathematical compression from lossy heuristic summarisation |
| **`M15`** | Exact Bit-Width / Coefficient-Swell Control | Track exact rational numerator+denominator bit-lengths during algebraic tightening and quotient projection | Prevents exact arithmetic from stalling on exponential intermediate expression swell (`DI-3`) |
| **`M16`** | Irreversible-Step Accounting | Separate non-injective algebraic merges/cancellations (`ADD`, `SUB`, `MUL`, `SQUARE`) from reversible structural routing (`VAR`, `CONST`, `DEF_INTRO`, `DEF_REF`) as a lower-bound proxy for thermodynamic/logical work | Connects Extended-Frege proof compression directly to Landauer erasure floors |

*Note added 2026-12-19 (issue #4, items 7, 8 and 12).* In Suite A the 2000-bit limit is an abort (`BIT_CAP_REACHED`, parameter `bit_cap`), not a control of coefficient growth; the run stops without a result when the next $\alpha$ would exceed it.

### Layers 4 & 5 — Bedrock Walls & Formal Stop Sign

At Layer 4, recursive questioning yields **zero** new buildable operators (`0` at Layer 4, `0` at Layer 5; total yield profile `(8, 5, 3, 0, 0) = 16`) because every remaining question hits one of four hard mathematical or physical walls:

1. **Gödel / Church / Turing / Rice Wall:** No general algorithm decides truth or semantic equivalence for arbitrary recursively axiomatised theories containing arithmetic.
2. **Extended-Frege / Proof-Complexity Wall (Cook–Reckhow):** Whether polynomially bounded proofs exist for all tautologies is equivalent to $\mathrm{NP} = \mathrm{coNP}$; optimal definition discovery cannot be universally polynomial-time unless major complexity separations collapse.
3. **Kolmogorov–Chaitin / Lawvere Fixed-Point Wall:** Shortest proof / shortest description length $K(\cdot)$ is uncomputable; every practical $\Delta K$ compressor computes sound upper bounds against an explicit reference proof system.
4. **Landauer Physical Wall ($k_B T \ln 2$):** Irreversible logical merges in verification hardware cannot dissipate less than $k_B T \ln 2$ per erased bit; `M16` can reduce irreversible step counts drastically via shared definitions, never below the physical limit of the remaining irreversible computation.

Stopping at Layer 5 is therefore forced by structure rather than fatigue: pushing past bedrock produces metaphysics rather than falsifiable operators.

---

## Destructive-Interference Gates (`DI-1..DI-4`)

Composing operators can fail even when each individual operator works in isolation. Verge pre-registers four explicit interference gates:

| Gate | Interaction | Failure Mode Caught | Enforcement |
|---|---|---|---|
| **`DI-1`** | `M3` (EF Compression) $\times$ `M9` (Reverse-Math) | **Silent Axiom Inflation:** A shorter factored proof achieves $\Delta K > 0$ only by smuggling in stronger axioms (`Classical.choice`, `propext`, `MUL_INV`, `sorryAx`) absent from the baseline | Reject any compression whose axiom union is not a subset of the baseline axiom union (`m3_m9_di1_axiom_inflation_rejected` in Lean + live `check_di1_axiom_inflation` in `verge/lean_axiom_auditor.py`) |
| **`DI-2`** | `M13` (Lakatos Loop) $\times$ `M5` (Multi-Mode Refutation) | **Local-Mode Trapping:** Tightening against only the first violating coordinate oscillates or converges slowly on multi-mode pencils | Require rank-expanding multi-mode refutation + RREF subspace projection (`Q_MM` naive ablation witnesses stall; multi-mode RREF hits exact $7/3$ in `1` step) |
| **`DI-3`** | `M13`/`M3` $\times$ `M15` (Bit-Width Control) | **Exact Rational Coefficient Swell:** Naive exact-$\mathbb{Q}$ iteration blows past `2000`-bit rationals before reaching $\alpha^*$ | Enforce bit-width accounting (`Q_MM` naive ablation exceeds `2000` bits and halts; RREF projection stays at exact small-integer rationals; Suite B tracks exact coefficient bit compression) |
| **`DI-4`** | `M3` (Compression) $\times$ `M14` (Zero Distortion) | **Lossy Shortcut Leakage:** Compressing proof representations by dropping side conditions or accepting approximate checks violates soundness ($D > 0$) | Every Suite A SOS certificate checks to exact `0/1` residual; every Suite B polynomial checks identically in $\mathbb{Q}[x_0,\dots,x_{N-1}]$; every Lean theorem passes `leanchecker --fresh` |

*Note added 2026-12-19 (issue #4, F-lakatos-1, F-lakatos-6, F-claims-17).* What the Suite A data show for `DI-2` and `DI-3`, measured with the code of this date: the 1-step multi-mode result holds from $\alpha_0 = 0$, where the step-0 witnesses span the whole space on `Q_WCS` and `Q_MM`, so the step is the largest rational root of $\det(\alpha A + C)$; over 40 starts $\alpha_0 = (k/40)\,\alpha^*$ the multi-mode strategy on `Q_MM` takes 1 to 4 steps and stops at the 2000-bit cap from 4 starts. The `Q_MM` naive stall depends on the coordinate order (20 of 24 orders stop, 4 converge in 4 steps); in the shipped order the naive iteration stays in the span of the first three coordinates, the largest evaluated $\alpha$ has 505 bits, and the 2001 bits are those of a candidate that is not evaluated. "RREF projection stays at exact small-integer rationals" holds for the runs from $\alpha_0 = 0$ only.

---

## Stage-1 & Stage-2 Falsification Gates (All Passed)

1. **Pure-`Init` Formal Core:** `65/65` public theorems (`86/86` including private helpers) in `VergeCore` with literal `[]` axioms, `0` warnings under `-DwarningAsError=true`, `leanchecker --fresh VergeCore` exit `0`.
2. **Suite A (`M13`):** Exact `1`-step convergence via multi-mode RREF on `Q_Schur` (`9/2`), `Q_WCS` (`247/210`), and `Q_MM` (`7/3`); exact `0/1` SOS residual; $\alpha^* \pm \varepsilon$ sharpness for $\varepsilon \in \{1, 10^{-1}, 10^{-3}, 10^{-6}\}$; explicit witness of `DI-2`/`DI-3` stall under naive ablation; explicit witness of non-exactness under 24-step dyadic bisection.
3. **Suite B (`M3+M2+M16`):** Strictly increasing $\Delta K$ and compression ratio across $N \in \{3,4,5,6,8,10,12\}$, clearing $\ge 10\times$ at $N=10$ (measured `160.0x`, `236.9x` at $N=12$), `20/20` random non-invariant nulls strictly negative, and asymmetric target control strictly negative (`-44`).
4. **Suite C (`M9+DI-1`):** `100%` drop-one sharpness across `P1–P4`, concrete algebraic countermodels on $(\mathbb{N},+,\cdot)$ and $(\mathbb{Z},+,\cdot)$, `0` false prunes on `P4_TightControl_Null`, and `2/2` planted axiom inflations rejected by `DI-1`.
5. **Stage-2 Live Lean 4 `M9` Auditor:** Zero-modification kernel metaprogram running across both `VergeCore` (`86` user theorems) and `HoneCore` (`219` user theorems) plus adversarial Lean 4.36.0 fixtures catching `2/2` planted dead `Prop` hypotheses, `1/1` planted dead value binder, and planted `propext`/`Classical.choice` inflation with `0` false positives.

*Note added 2026-12-19 (issue #4, F-lakatos-1, F-lakatos-2, F-lakatos-12, F-claims-9).* Gate 2 as written records the outcome from $\alpha_0 = 0$. The "non-exactness under 24-step dyadic bisection" cannot fail: bisection of $[0, 10]$ only evaluates points $10k/2^j$, and none of the thresholds has that form; from $[0, 16]$ bisection ends exactly on $9/2$. The code now gates only checks that can fail: multi-mode and sequential runs from $\alpha_0 = 0$ converge to $\alpha^*$, every run that reports convergence reports $\alpha^*$, the bisection-with-reconstruction baseline recovers $\alpha^*$, and the $\alpha^* \pm \varepsilon$ probes refute and certify. A fourth family `Q_Cong5` ($\alpha^* = 2$, step-0 witnesses of rank 4 in dimension 5) was added; the start sweep, the coordinate-order ablation and the baseline check counts are reported as measurements, not as gates.
