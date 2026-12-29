# Exact `int64` Shifted-Cholesky Gram-Residual Gershgorin PSD Certification

Author: Ahraz Arifuddin

Standard floating-point Cholesky factorization checks positive definiteness only up to rounding error, and unshifted integer-rounded factors typically leave near-zero residual diagonals ($E_{ii} \approx 0$) alongside small nonzero off-diagonals ($E_{ij} \ne 0$), which immediately fail Gershgorin diagonal dominance. Shifting the matrix before factoring ($M_\delta = M - \delta I$) moves the rounding budget cleanly onto the residual diagonal so that $M = G G^\top + E$ can be certified strictly positive definite in pure integer arithmetic, with an explicit signed `int64` overflow bound.

## Pure-`Init` Lean 4 Formalization (`Int64GramPsd`)

Built under Lean `v4.36.0` with zero external packages (`Init` only), zero `sorry`, and zero axioms (`#print axioms` prints no axioms for all 131 public theorems, verified by `leanchecker --fresh`).

- `Int64GramPsd/Arithmetic.lean`: constructive `Int` algebra and order lemmas (`[]` axioms).
- `Int64GramPsd/Quadratic.lean`: finite indexed sums, Gram matrices $(G G^\top)_{ij}$, quadratic-form additivity, and universal Gram nonnegativity $v^\top (G G^\top) v = \sum_c (v^\top G_{\cdot c})^2 \ge 0$ for all dimensions $n, k$.
- `Int64GramPsd/Gershgorin.lean`: integer Cauchy–AM–GM pairwise square identities, universal Gershgorin weak PSD and strict PD theorems for symmetric residuals $E$, and the universal Gram-residual lift $M = G G^\top + E \succ 0$.
- `Int64GramPsd/ShiftedCholesky.lean`: formal unshifted obstruction ($E_{ii} = 0$ and $E_{ij} \ne 0$ strictly violates Gershgorin), quantitative shift-margin restoration ($\delta > (n-1)\tau$), and denominator-clearing homogeneity $v^\top M (c w) = c^2 (w^\top M w)$ lifting integer strict PD directly to rational vectors.
- `Int64GramPsd/Int64Bounds.lean`: universal signed `int64` overflow-safety theorem (`INT64_MIN = -2^63`, `INT64_MAX = 2^63 - 1`) proving every Gram entry, residual entry, off-diagonal absolute sum, and Gershgorin margin remains strictly inside signed `int64` whenever $(n + 2)(m_{\max} + k g_{\max}^2) \le 2^{63} - 1$, plus concrete benchmarks for $n \in \{4, 16, 64\}$.
- `Int64GramPsd/Sylvester.lean`: exact $2 \times 2$ and $3 \times 3$ Schur-complement / Bareiss leading-principal-minor strict PD equivalences over $\mathbb{Z}$.
- `Int64GramPsd/Witnesses.lean`: executable boolean certificate checker `checkSound` bridged to strict PD, certified positive shifted witnesses ($n = 2, 3, 4$), and formally rejected negative witnesses (indefinite negative Rayleigh quotient, singular rank-deficient PSD null vector, unshifted zero-diagonal failure, and asymmetric residual).
- `VerifyAxioms.lean`: exhaustive `#print axioms` audit across all 131 public theorems.

## Exact-Integer Python Verification (`verify_int64_gram_psd.py`)

Stdlib-only exact-integer harness (zero floats in exact checks, zero bare `assert`s) writing deterministic sorted JSON `INT64_GRAM_PSD_CERT.json` (SHA-256 `4c3fed27d6828d9b241802e1bcbabc88cf648c89632579ef24e862144bcdf88e`):

- `104/104` checks passing (`failures = 0`) across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (bit-identical JSON across all three modes).
- Unshifted vs shifted pass rate: `0/11` unshifted vs `11/11` shifted (`100%`), including `2/2` certified at $n = 64$.
- Adversarial kill rate: `8/8` (`100%`).
- Independent exact Bareiss principal-minor cross-check agreement: `10/10` (`100%`).

## Reproduction

```bash
cd studies/int64_gram_psd_cert
lake build
lake env leanchecker --fresh Int64GramPsd
lake env leanchecker --fresh VerifyAxioms
python3 -I -B verify_int64_gram_psd.py
python3 -I -O -B verify_int64_gram_psd.py
python3 -I -B -W error verify_int64_gram_psd.py
sha256sum -c SHA256SUMS
```
