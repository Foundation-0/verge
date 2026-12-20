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

> Note (2026-12-19, Suite B, issue #5, audit F-efcomp-8): `verge/ef_compression.py` does not synthesise definitions or project onto invariant generators. For a bank given by hand it decides exactly, by linear algebra over $\mathbb{Q}$, whether each target is a linear combination of products of the bank's definitions, builds the target from the solution, and reports $\Delta K$ as a difference of node counts (expression sizes) against two baselines; no bank is admitted or rejected.

### Layer 2 — Structural Unifications (`5` Operators: `M9–M13`)

Asking why `M1–M8` still operate as separate passes collapses them into five deeper operators:

| ID | Operator | Exact Mathematical Target | What It Unifies |
|---|---|---|---|
| **`M9`** | Proof-Term Minimisation / Automatic Reverse-Math | Given proof term $p : T$ under ambient axioms $\Gamma$, extract minimal footprint $T_{\min}(p) \subseteq \Gamma$, strip dead hypotheses (`!hasLooseBVar 0`), and verify drop-one sharpness | Removes hidden `propext`/`Classical.choice` bloat and over-strong premises |
| **`M10`** | Functorial Structure Transport | Transport verified theorems across structure-preserving equivalences without re-deriving proof bodies | Eliminates duplicated proofs across isomorphic representations |
| **`M11`** | Stratification & Singularity Isolation | Separate generic smooth strata from lower-dimensional boundary/degenerate loci where `0/0` or rank drops occur | Prevents brittle global hypotheses from collapsing at measure-zero boundaries |
| **`M12`** | Certified Approximation-to-Exact Lifting | Lift bounded-precision numerical candidates via exact rational reconstruction + kernel residual check (`0/1` exact equality) | Turns fast numerical discovery into zero-gap formal certificates |
| **`M13`** | Executable Lakatos Loop (`Prove \|\| Refute \|\| Tighten`) | Run prover and multi-mode refuter concurrently on parametric conjecture $P(\alpha)$; lift refuting rays into canonical RREF subspace $V$, compute exact subspace determinant boundary $\alpha_{\mathrm{next}}$, and iterate to exact sharp threshold $\alpha^*$ | Unifies proof search, counterexample generation, and conjecture revision into one exact loop |

### Layer 3 — Physical & Information-Theoretic Compression (`3` Operators: `M14–M16`)

Asking why `M9–M13` still face search and verification cost exposes the fundamental cost geometry of proof objects:

| ID | Operator | Exact Mathematical Target | Bedrock Boundary |
|---|---|---|---|
| **`M14`** | Zero-Distortion Rate-Distortion Proof Frontier | Soundness imposes a strict zero-distortion constraint ($D = 0$): compression is admissible only along the Pareto frontier that leaves truth value and kernel checkability invariant | Distinguishes lossless mathematical compression from lossy heuristic summarisation |
| **`M15`** | Exact Bit-Width / Coefficient-Swell Control | Track exact rational numerator+denominator bit-lengths during algebraic tightening and quotient projection | Prevents exact arithmetic from stalling on exponential intermediate expression swell (`DI-3`) |
| **`M16`** | Irreversible-Step Accounting | Separate non-injective algebraic merges/cancellations (`ADD`, `SUB`, `MUL`, `SQUARE`) from reversible structural routing (`VAR`, `CONST`, `DEF_INTRO`, `DEF_REF`) as a lower-bound proxy for thermodynamic/logical work | Connects Extended-Frege proof compression directly to Landauer erasure floors |

> Note (2026-12-19, Suite B, issue #5, audit F-efcomp-7, F-efcomp-9): Suite B no longer reports an irreversible-step count. It reports the number of nodes by opcode for each DAG, in the same units on both sides; no bit-erasure or energy quantity is computed, so no Suite B number supports the `M16` row above or the Landauer item below. For `M15`, Suite B reports the largest coefficient size (numerator bits + denominator bits) over all expanded node values: `14` bits on the shared baseline and `7` on the bank DAG at $N=10$ (`16` and `7` at $N=12$), and the number of stored terms separately.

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

> Note (2026-12-19, Suite B, issue #5, audit F-efcomp-9): the Suite B figure behind the `DI-3` entry summed coefficient bit lengths over every stored monomial of every node, so it tracked the number of stored monomials, not coefficient size. Suite B shows no coefficient swell: the largest coefficient is `14` bits on the hash-consed baseline and `7` on the bank DAG at $N=10$ (see the note at the end of Layer 3).

---

## Stage-1 & Stage-2 Falsification Gates (All Passed)

1. **Pure-`Init` Formal Core:** `65/65` public theorems (`86/86` including private helpers) in `VergeCore` with literal `[]` axioms, `0` warnings under `-DwarningAsError=true`, `leanchecker --fresh VergeCore` exit `0`.
2. **Suite A (`M13`):** Exact `1`-step convergence via multi-mode RREF on `Q_Schur` (`9/2`), `Q_WCS` (`247/210`), and `Q_MM` (`7/3`); exact `0/1` SOS residual; $\alpha^* \pm \varepsilon$ sharpness for $\varepsilon \in \{1, 10^{-1}, 10^{-3}, 10^{-6}\}$; explicit witness of `DI-2`/`DI-3` stall under naive ablation; explicit witness of non-exactness under 24-step dyadic bisection.
3. **Suite B (`M3+M2+M16`):** Strictly increasing $\Delta K$ and compression ratio across $N \in \{3,4,5,6,8,10,12\}$, clearing $\ge 10\times$ at $N=10$ (measured `160.0x`, `236.9x` at $N=12$), `20/20` random non-invariant nulls strictly negative, and asymmetric target control strictly negative (`-44`).
4. **Suite C (`M9+DI-1`):** `100%` drop-one sharpness across `P1–P4`, concrete algebraic countermodels on $(\mathbb{N},+,\cdot)$ and $(\mathbb{Z},+,\cdot)$, `0` false prunes on `P4_TightControl_Null`, and `2/2` planted axiom inflations rejected by `DI-1`.
5. **Stage-2 Live Lean 4 `M9` Auditor:** Zero-modification kernel metaprogram running across both `VergeCore` (`86` user theorems) and `HoneCore` (`219` user theorems) plus adversarial Lean 4.36.0 fixtures catching `2/2` planted dead `Prop` hypotheses, `1/1` planted dead value binder, and planted `propext`/`Classical.choice` inflation with `0` false positives.

> Note (2026-12-19, Suite B gate 3, issue #5, audit F-efcomp-1, -3, -10, -11, F-claims-1): the counts behind gate 3 changed. The baseline no longer builds the $N^2$ identically zero summands of $T_6$, every count is a hash-consed DAG or the unshared-tree size of one, and the bank DAG no longer squares $p_1$ twice. At $N=10$ the unshared-tree baseline has `9441` nodes, the hash-consed baseline `2790`, and the bank DAG `56` (was `10241` and `64`); the `>= 10x` gate is now evaluated against the hash-consed baseline: `1395/28` (`49.8x`), and `4585/64` (`71.6x`) at $N=12$; the tree ratios are `9441/56` (`168.6x`) and `7951/32` (`248.5x`). $\Delta K > 0$ and strict increase of $\Delta K$ and of both ratios are checked at every grid $N$ (the code exempted $N=3$ before); $\Delta K$ is positive against both baselines from $N=2$, the smallest $N$ the engine accepts. The two null gates had no failure path: both returned minus the size of a definition bank. They are now measurements without a required sign: 20 seeded banks of the same shape are each tested for every target by the same procedure, and $\Delta K$ (shared) came out negative in `20`, zero in `0`, positive in `0`; the asymmetric targets with the bank give $\Delta K$ `-52` (trees), `-33` (shared) and `+71` (tree baseline against shared bank DAG). The previous `-44` was minus the node count of the bank at $N=8$. A bank with no $S_N$-invariant definition, $\{x_0,\ x_1+\dots+x_{N-1},\ x_1^2+\dots+x_{N-1}^2\}$, gives `46` nodes at $N=8$ with the same hand-written closed forms, against `48` for the invariant bank.
