# M13 x M4: polynomial and conic Lakatos lifting in exact Q

Code: `verge/lmi_lakatos.py`. Certificate: `certificate.json` (output of
`python3 -m verge.lmi_lakatos`). Independent checker: `verify.py`. Test:
`tests/test_lmi_lakatos.py`.

Every number below is printed by `verify.py`, by the test, or by the commands of section 10;
the few numbers from one-off checks outside these are marked as such. Evidence labels:

- **PROVEN**: checked by the Lean kernel. **No claim in this result carries this label.**
- **VERIFIED**: finite exact check of the committed instances. Not a proof about other inputs.
- **KNOWN**: classical statement, cited by name and year; where the argument is short it is
  written out below. The written arguments were not machine-checked.
- **CONJECTURE**: unproven.
- *Measured*: an observation about this implementation on these inputs (round counts, bit
  sizes, status counts). Reproducible by regeneration; not a mathematical claim.

## 1. Objects

`A`, `C`, `N_1..N_K` are symmetric n x n matrices over Q, and

    G(alpha, lam) = alpha*A + C + sum_k lam_k*N_k,
    F = {(alpha, lam) in R x R^K : G(alpha, lam) is positive semidefinite},
    alpha* = inf {alpha : (alpha, lam) in F}.

For K = 0 this is the pencil `M(alpha) = alpha*A + C` of `verge.lakatos` (Suite A).
An *SOS certificate* of a matrix `M` is a list of pairs `(d_j, l_j)` with rational `d_j > 0`
and `sum_j d_j * l_j l_j^T = M` entrywise. A *witness* is a nonzero integer vector.

## 2. Certificate logic (KNOWN, written out; not Lean-checked)

These hold for all inputs. They are the weak-duality argument for semidefinite programs
(Vandenberghe and Boyd, 1996) and the theorem of the alternative of Farkas (1902) in the form
needed here.

**L1 (upper bound).** If `G(a1, lam1)` has an SOS certificate then `(a1, lam1)` is in `F`, so
`alpha* <= a1`. Proof: `x^T G x = sum_j d_j (l_j . x)^2 >= 0`.

**L2 (lower bound).** Let `v_1..v_m` be witnesses and `y_i > 0` with
`sum_i y_i v_i^T A v_i = 1` and `sum_i y_i v_i^T N_k v_i = 0` for every k. Then every
`(alpha, lam)` in `F` has `alpha >= -sum_i y_i v_i^T C v_i`.
Proof: `0 <= sum_i y_i v_i^T G(alpha, lam) v_i = alpha + sum_i y_i v_i^T C v_i`. The inequality
holds because `G` is positive semidefinite and `y_i > 0`; the equality is the two identities.

**L3 (exact optimum).** If the bounds of L1 and L2 coincide, `alpha*` equals that value and is
attained. Status `EXACT_PRIMAL_DUAL` is exactly this pair of certificates.

**L4 (infeasible).** If `y_i > 0`, `sum_i y_i v_i^T A v_i = 0`, `sum_i y_i v_i^T N_k v_i = 0`
for every k and `sum_i y_i v_i^T C v_i < 0`, then `F` is empty: for any `(alpha, lam)` the sum
`sum_i y_i v_i^T G v_i` equals `sum_i y_i v_i^T C v_i < 0`.

**L5 (unbounded).** If `(a1, lam1)` is in `F` and `-A + sum_k mu_k N_k` has an SOS certificate
then `(a1 - t, lam1 + t*mu)` is in `F` for all `t >= 0`, so `alpha* = -infinity`.

**L6 (box-conditional bounds).** Write `row_i = (v_i^T A v_i, v_i^T N_1 v_i, ..)` and
`rhs_i = -v_i^T C v_i`, so `row_i . x >= rhs_i` for `x = (alpha, lam)` in `F`. If `y_i > 0` and
nonnegative multipliers `l`, `u` on the box `lower <= x <= upper` satisfy
`sum_i y_i row_i + l - u = e_alpha`, then every point of `F` inside the box has
`alpha >= sum_i y_i rhs_i + l.lower - u.upper`. With `0` in place of `e_alpha` and a positive
right-hand side, `F` has no point inside the box. These bounds say nothing outside the box;
the statuses that rest on them end in `_WITHIN_BOX` and name the box in `caps_fired`.

**L7 (one parameter, exact).** If `M(a)` has an SOS certificate and a witness `v` has
`v^T M(a) v = 0` and `v^T A v > 0`, then `min {alpha : M(alpha) PSD} = a`.
Proof: for `alpha < a`, `v^T M(alpha) v = (alpha - a) v^T A v < 0`.

**L8 (one parameter, enclosure).** If a witness `w` has `w^T M(lo) w < 0` and
`w^T A w >= 0`, `M(hi)` has an SOS certificate and `lo < hi`, then `{alpha : M(alpha) PSD}`
has a minimum `alpha*` and `lo < alpha* <= hi`.
Proof: for `alpha <= lo`, `w^T M(alpha) w = w^T M(lo) w - (lo - alpha) w^T A w < 0`. The set is
closed, contains `hi` and lies above `lo`.

**L9 (one parameter, algebraic description).** Let `k_1..k_r` satisfy `A k = C k = 0`, let `J`
be an index set such that the unit vectors `e_j (j in J)` together with the `k_i` form a basis
of Q^n, and let `D(alpha) = det(alpha*A_JJ + C_JJ)` be a nonzero polynomial. Then
`D(alpha*) = 0` for the `alpha*` of L8.
Proof: for `x = sum_J c_j e_j + k`, `x^T M x = c^T M_JJ c`, so `M` is PSD iff `M_JJ` is. If
`M_JJ(alpha*)` were nonsingular it would be positive definite, and then `M_JJ(alpha)` would
stay positive definite slightly below `alpha*`, contradicting minimality.
Consequence: if the square-free part of `D` has exactly one root in `(lo, hi]` (Sturm, 1829)
and no rational root in `[lo, hi]`, then `alpha*` is that root and is irrational.

**L10 (binary forms).** Let `z = (x^d, x^(d-1) y, .., y^d)`. For a symmetric matrix `Q`,
`z^T Q z = sum_m (sum_{i+j=m} Q_ij) x^(2d-m) y^m`. If the anti-diagonal sums of `A_g`, `C_g`
are the coefficients of the forms `a`, `c` and those of every `N_k` vanish, then
`z^T G(alpha, lam) z = alpha*a + c` for all `(alpha, lam)`, and an SOS certificate of
`G(alpha, lam)` writes `alpha*a + c` as `sum_j d_j (l_j . z)^2`. The symmetric matrices with
vanishing anti-diagonal sums form a space of dimension `d(d-1)/2`; when the `N_k` are a basis
of it, `alpha*` of the lifted problem equals `inf {alpha : alpha*a + c is a sum of squares}`
(Gram matrix method; Choi, Lam and Reznick, 1995).

**L11 (sharpness for nonnegativity).** If `p* = alpha* a + c` is a sum of squares and a point
`P != 0` has `p*(P) = 0` and `a(P) > 0`, then for every `alpha < alpha*` the form
`alpha*a + c` is negative at `P`. So `alpha*` is also `min {alpha : alpha*a + c >= 0 on R^2}`,
without using Hilbert's theorem.

**L12 (binary forms, irrational threshold).** If `a` is positive away from the origin, the set
`{alpha : alpha*a + c >= 0}` has a minimum, and at the minimum the form has a real zero on the
unit circle (otherwise a slightly smaller alpha would still work). A real zero of a
nonnegative form has even multiplicity, so the Sylvester determinant of `p(1, t)` and its
`t`-derivative, taken with formal degrees `2d` and `2d - 1`, vanishes at the minimum. By
Hilbert (1888) a nonnegative binary form is a sum of squares, so this minimum is the `alpha*`
of L10. This argument is used only for `a = (x^2 + y^2)^d`. For any other `a`, and when the
determinant is identically zero (then `alpha*a + c` has a repeated factor for every alpha), an
enclosure carries `threshold_identification` NOT_ATTEMPTED_A_NOT_CIRCLE_POWER or
DISCRIMINANT_IDENTICALLY_ZERO and no polynomial; the checker recomputes which label applies and
rejects a polynomial claimed outside the scope of this argument.

## 3. Claims

| # | Claim | Label |
|---|---|---|
| C1 | The certificate formats of section 2 imply the stated bounds for every input. | KNOWN (written argument, not Lean-checked) |
| C2 | The three Suite A pencils have thresholds `9/2`, `247/210`, `7/3` (status `EXACT`). | VERIFIED |
| C3 | Five pencils with irrational thresholds are enclosed at four widths each (20 runs); in each run the threshold is the unique root of the listed square-free polynomial in `(lo, hi]` and is irrational. | VERIFIED per run (uses L8, L9; Sturm 1829) |
| C4 | Two pencils whose determinant polynomials have coefficients of 85 and 270 bits have the planted rational thresholds (80 and 150 bits). | VERIFIED |
| C5 | In the planted multi-parameter families every `EXACT_PRIMAL_DUAL` result equals the planted optimum and every reported bracket contains it. | VERIFIED per instance |
| C6 | Eight binary quartics and sextics have the listed rational sum-of-squares thresholds, each sharp for nonnegativity through an exhibited rational zero. | VERIFIED (uses L10, L11) |
| C7 | Three binary forms have irrational thresholds inside the listed brackets; two further forms have thresholds inside the listed brackets that are not identified. | VERIFIED given Hilbert 1888 (KNOWN) and L12; the two unidentified brackets use L1, L2 and L10 only |
| C8 | Withdrawn. An earlier version conjectured that the loop returns `EXACT_PRIMAL_DUAL` on every instance of the small planted generator (seen on 42 of 42). That is false: (seed, K) = (92, 1), (132, 2), (164, 2), (280, 2) end `ENCLOSURE` at the default target width 1/1000, each bracket containing the planted rational optimum, and end `EXACT_PRIMAL_DUAL` at width 1/10^6. | VERIFIED for these four instances (in the certificate). *Measured*: 899 of 903 instances over seeds 1-301, K = 1, 2, 3 end `EXACT_PRIMAL_DUAL`, these four do not (section 10; not part of the test) |

Nothing is claimed for forms in more than two variables. There a nonnegative form need not be
a sum of squares (Hilbert, 1888; explicit example by Motzkin, 1967), so the lifted threshold
would only be an upper bound for the nonnegativity threshold.

## 4. VERIFIED facts, per instance

### 4.1 Univariate tools

- 5 rational-root cases, 7 rational roots, each confirmed by exact evaluation; completeness
  confirmed by the checker's own Sturm-based search. Largest coefficient: 93 bits.
- At fd48e34 (`verge/lakatos.py` is unchanged at 4d22f22) the divisor search
  `verge.lakatos.exact_rational_roots` returns an empty list on 2 of the 5 cases
  (`large_coefficients`, `mersenne_ratio`) although rational roots exist. It stops when the
  leading or constant coefficient exceeds 10^9 in absolute value: it finds the root of
  `x - 1000000000` and returns an empty list for `x - 1000000001`. These are test output,
  printed under `verge_lakatos_report_only` and not gated, so the test does not depend on
  that module's behaviour; the certificate does not contain them.
- 8 simplest-rational cases in the certificate; in the test, 400 seeded intervals agree with a
  brute-force search and with the Stern-Brocot parents rule (Stern, 1858; Brocot, 1861), and
  399 midpoints are rejected as not simplest.
- Test: 12 Sturm-count cases on constructed polynomials; 40 seeded polynomials with planted
  rational roots, 40 of 40 matching the planted set (and, at fd48e34, the divisor search;
  reported, not gated).

### 4.2 One-parameter pencils

Suite A, status `EXACT`: `Q_Schur` 9/2, `Q_WCS` 247/210, `Q_MM` 7/3. At fd48e34 the matrices
equal those of `verge.lakatos.build_suite_a` and the kernel vectors are proportional to its
canonical rays (test output, reported and not gated).

Irrational thresholds, status `ENCLOSURE`. `bits` = numerator bits + denominator bits; the
"bisection" columns are the endpoints of a plain Sturm bisection to the same width.

| family (size) | polynomial (ascending) | width | lo | hi | lo/hi bits | bisection lo/hi bits |
|---|---|---|---|---|---|---|
| golden_ratio (2) | -1, -1, 1 | 1/10 | 8/5 | 5/3 | 7/5 | 10/8 |
| | | 1/1000 | 55/34 | 89/55 | 12/13 | 16/22 |
| | | 1/10^6 | 2584/1597 | 4181/2584 | 23/25 | 42/36 |
| | | 1/10^12 | 2178309/1346269 | 3524578/2178309 | 43/44 | 82/68 |
| heptagon_cubic (3) | 1, -2, -1, 1 | 1/10 | 7/4 | 11/6 | 6/7 | 12/8 |
| | | 1/1000 | 200/111 | 155/86 | 15/15 | 22/26 |
| | | 1/10^6 | 1674/929 | 2975/1651 | 21/23 | 46/42 |
| | | 1/10^12 | 5743181/3187225 | 3165073/1756483 | 45/43 | 84/86 |
| singular_A (3) | -1, -3, 2 | 1/10 | 7/4 | 9/5 | 6/7 | 10/12 |
| | | 1/1000 | 73/41 | 130/73 | 13/15 | 26/12 |
| | | 1/10^6 | 5873/3298 | 2705/1519 | 25/23 | 46/44 |
| | | 1/10^12 | 2015903/1132036 | 2581921/1449885 | 42/43 | 84/86 |

`path4_reducible_quartic` (size 4, polynomial 1, 0, -3, 0, 1) and `common_kernel_golden`
(size 3, polynomial -1, -1, 1 after removing a common kernel vector) have the golden ratio as
threshold and return the same four brackets as `golden_ratio`.

Degenerate inputs: `rational_with_common_kernel` EXACT (threshold 5/6);
`never_psd_negative_on_ker_A` and `A_zero_C_indefinite` NEVER_PSD (NEGATIVE_ON_KER_A);
`never_psd_isotropic` NEVER_PSD (ISOTROPIC_KER_A_VECTOR); `psd_for_all_alpha`
PSD_FOR_ALL_ALPHA; `A_not_psd` OUT_OF_SCOPE_A_NOT_PSD.

Large coefficients: `rational_2x2` EXACT at 1000000000001/1000000000000 and
`mersenne_ratio_3x3` EXACT at 618970019642690137449562111/2305843009213693951. On both, at
fd48e34, `verge.lakatos.run_lakatos_loop` (strategy `multimode_rref`) reports
`converged: false`, and `exact_rational_roots` returns an empty list for the determinant
polynomial (test output, reported and not gated).
In a copy of the repository in which `exact_rational_roots` was replaced by the cutoff-free
`rational_roots_exact` of this module (a check run once, not part of the test),
`run_lakatos_loop` converged on both pencils, the test still passed and the certificate
regenerated byte for byte.

### 4.3 Multi-parameter planted instances (all 4 x 4)

Each instance has a planted feasible point and a planted dual certificate, so its optimum is
known (the checker re-verifies both from the JSON). Parameters unless stated: target width
1/1000, `max_rounds` 60, `max_bits` 4000, `scale_cap` 32, `lam_box` 64, `alpha_box` 1024.

| family | K | instances | EXACT_PRIMAL_DUAL | ENCLOSURE | NOT_CONVERGED | rounds min-max | max point bits | max cut entry bits |
|---|---|---|---|---|---|---|---|---|
| planted_small (seeds 1-8) | 1 | 8 | 8 | 0 | 0 | 3-8 | 52 | 9 |
| | 2 | 8 | 8 | 0 | 0 | 5-9 | 67 | 7 |
| | 3 | 8 | 8 | 0 | 0 | 7-11 | 92 | 7 |
| planted_rank2 (seeds 1-4) | 1 | 4 | 4 | 0 | 0 | 4-6 | 53 | 7 |
| | 2 | 4 | 4 | 0 | 0 | 6-8 | 67 | 9 |
| | 3 | 4 | 4 | 0 | 0 | 5-8 | 77 | 8 |
| planted_wide (seeds 1-6) | 1 | 6 | 3 | 3 | 0 | 3-12 | 67 | 11 |
| | 2 | 6 | 1 | 5 | 0 | 13-24 | 104 | 10 |
| | 3 | 6 | 1 | 5 | 0 | 21-44 | 129 | 11 |
| planted_wide_tight (seeds 1-3; width 1/10^9, `max_rounds` 40) | 1 | 3 | 2 | 1 | 0 | 3-8 | 80 | 24 |
| | 2 | 3 | 1 | 0 | 2 | 13-40 | 158 | 18 |
| | 3 | 3 | 0 | 0 | 3 | 40-40 | 141 | 14 |
| holdout_small (seeds 101-106) | 1 | 6 | 6 | 0 | 0 | 3-8 | 44 | 8 |
| | 2 | 6 | 6 | 0 | 0 | 5-9 | 75 | 6 |
| | 3 | 6 | 6 | 0 | 0 | 4-13 | 93 | 7 |
| holdout_wide (seeds 101-104) | 1 | 4 | 1 | 3 | 0 | 7-14 | 66 | 10 |
| | 2 | 4 | 2 | 2 | 0 | 10-22 | 104 | 11 |
| | 3 | 4 | 0 | 4 | 0 | 19-45 | 136 | 21 |

Totals over these six families: 65 EXACT_PRIMAL_DUAL, 23 ENCLOSURE, 5 NOT_CONVERGED.
All 42 instances of the small generator in these families (`planted_small`, `holdout_small`)
are EXACT_PRIMAL_DUAL. Over seeds 1-301 the small generator has exactly four instances that
are not (measured, section 10); they are in the certificate as `small_generator_enclosures`
(default parameters: ENCLOSURE after 5, 8, 9 and 10 rounds, no cap fired) and
`small_generator_enclosures_tight` (target width 1/10^6: EXACT_PRIMAL_DUAL at the planted
optimum after 6, 9, 9 and 11 rounds).
Planted kernel entries are at most 3 in absolute value in the small families, 2 in
`planted_rank2` and between 40 and 45 in the wide families.

Caps on one instance (`planted_instance(1, 2)`): `max_bits` 30 gives NOT_CONVERGED with
`caps_fired = [max_bits]`; `max_rounds` 3 gives NOT_CONVERGED with `[max_rounds]`; `lam_box` 1
gives ENCLOSURE_WITHIN_BOX with `[lam_box, face_rounds]`, and its box-conditional bound lies
above the planted optimum (the box excludes the optimal `lam`); default caps give
EXACT_PRIMAL_DUAL with no cap fired. In the `lam_box` 1 run the recession sub-search stopped
at its round cap `face_rounds` (25) after certifying that no recession direction exists
(outcome EXCLUDED); every sub-search is listed in `stats.sub_searches` with its outcome and
caps, and for NOT_CONVERGED and the `_WITHIN_BOX` statuses its caps are also named in
`caps_fired`. In the whole certificate 6 sub-searches are recorded and this is the only
capped one.

Single instances: `infeasible` INFEASIBLE (L4); `unbounded` UNBOUNDED_BELOW (L5; `lam_box` was
active during the run and is named); `infeasible_within_box` INFEASIBLE_WITHIN_BOX with
`[lam_box]` (L6; the same problem with `lam_box` 128 is EXACT_PRIMAL_DUAL at 0, in the test);
`optimum_not_attained` (`[[alpha, 1], [1, lam]]`, infimum 0 not attained) OPTIMAL_WITHIN_BOX
at 1/64 with `[lam_box]`; `optimum_below_alpha_box` (`alpha* = -5000`) OPTIMAL_WITHIN_BOX
at -1024 with `[alpha_box]` (L6: both values hold only inside the box, which is named);
`A_not_psd` OUT_OF_SCOPE_A_NOT_PSD.

### 4.4 Binary forms

Gram size 3 with 1 null matrix for quartics, size 4 with 3 null matrices for sextics.

| form | degree | status | threshold or bracket | rational real zeros | rounds |
|---|---|---|---|---|---|
| quartic_x4_y4_x2y2: `x^4 + y^4 + alpha x^2 y^2` | 4 | EXACT_PRIMAL_DUAL | -2 (Gram parameter -1) | (1,1), (1,-1) | 5 |
| quartic_x4_y4_cross | 4 | EXACT_PRIMAL_DUAL | 1 | (1,-1) | 7 |
| quartic_planted_zero_2_1 | 4 | EXACT_PRIMAL_DUAL | 3/5 | (2,1) | 5 |
| sextic_circle_x2y2 | 6 | EXACT_PRIMAL_DUAL | 1/4 | (1,1), (1,-1) | 3 |
| sextic_x6_y6_x3y3 | 6 | EXACT_PRIMAL_DUAL | 1 | (1,1) | 7 |
| sextic_planted_two_zeros | 6 | EXACT_PRIMAL_DUAL | -1/2 | (1,1), (2,-1) | 7 |
| sextic_planted_one_zero | 6 | EXACT_PRIMAL_DUAL | 2/3 | (3,1) | 17 |
| quartic_sqrt2 | 4 | ENCLOSURE | 35/29 .. 169/140, irrational | | 7 |
| quartic_enclosure | 4 | ENCLOSURE | 71/64 .. 141/127, irrational | | 5 |
| sextic_enclosure | 6 | ENCLOSURE | 39/158 .. 24/97, irrational | | 14 |
| quartic_x4_y4_enclosure: `a = x^4 + y^4`, `c = -x^3 y - x^2 y^2` | 4 | ENCLOSURE | 91/88 .. 481/465, not identified (`a` is not `(x^2+y^2)^2`) | | 9 |
| sextic_double_circle_factor: `(x^2+y^2)^2 (alpha (x^2+y^2) - x^2 - x y)` | 6 | ENCLOSURE | 35/29 .. 227/188, not identified (discriminant identically zero) | | 13 |
| quartic_infeasible | 4 | INFEASIBLE | no alpha makes the form a sum of squares | | 6 |
| quartic_p_star_zero: `a = (x^2 + y^2)^2`, `c = -2a` | 4 | EXACT_PRIMAL_DUAL | 2; `p*` is the zero form | (1,0), one listed point with `a > 0` | 2 |

All eight exact cases are sharp for nonnegativity (L11). The listed zeros come from the
rational-root search on `p*` (plus the point (0, 1) when the leading coefficient vanishes),
whose completeness the checker re-derives; they are not read off the dual certificate. In 5 of
the 8 exact cases a dual witness is also a point evaluation `z(x0, y0)` at one of these zeros
(`dual_witness_point_evaluations`, gated in the test); in `quartic_x4_y4_x2y2`,
`sextic_circle_x2y2` and `sextic_planted_two_zeros` none is (for `x^4 + y^4 + alpha x^2 y^2`
the dual witnesses are (0, 1, 0) and (1, 0, 1)). For `quartic_p_star_zero` every point
is a zero of `p* = 0`; the certificate lists one point with `a > 0` and is flagged
`p_star_identically_zero`, and the checker accepts exactly that shape (there is no finite
zero set to compare with). The threshold polynomials of the
three identified enclosure cases have degrees 3, 3 and 7. For `quartic_sqrt2` and
`sextic_double_circle_factor` the test also checks the bracket against the closed form
(1 + sqrt 2)/2 by exact rational inequalities (both forms are nonnegative exactly when
`alpha (x^2 + y^2) - x^2 - x y` is, i.e. for `alpha` at least the largest eigenvalue of
`[[1, 1/2], [1/2, 0]]`).

## 5. What the checks do and do not show

`verify.py` shows, from the JSON alone and with its own arithmetic: every SOS residual is
exactly zero with positive weights; every dual identity of L2, L4, L6 holds; every witness
value has the claimed sign; every bracket is ordered and within the requested width; every
enclosure polynomial is the one it recomputes from the matrices (determinant by elimination
and interpolation) and has exactly one root in the bracket and no rational root there; lifting
identities and the null-basis count and rank; every claimed zero is a zero and the list of
rational zeros is complete; planted optima; the consistency of the summaries with the runs;
the bit counts of the reported bounds and certificates; that every cap name is one of the five
known names and that the sub-search records follow the naming rule. It then regenerates the
certificate and compares bytes.

It does not show:

- that Part A accepts every honest solver output: it was run on the committed instances and
  on the few extra cases of the test (for example the golden ratio pencil at width 10, whose
  report-only bisection baseline now continues until it isolates one root, as the checker
  requires);

- that the solver returns valid certificates on other inputs (the solver re-checks its own
  certificates before returning, but that is the same code);
- anything about convergence or running time;
- independence of authorship: the checker shares no code with the `verge` package for the
  re-checking part, but it was written alongside the solver, in the same language, on the
  same `fractions.Fraction`;
- for every family, the round counts, cut counts, LP-point and cut-entry bit sizes, cap
  names, sub-search records and the split of the non-exact runs into ENCLOSURE and
  NOT_CONVERGED: Part A copies these from the JSON and checks only their consistency with
  the summaries (a run relabelled NOT_CONVERGED with some known cap name is accepted). They
  rest on the byte regeneration alone, which runs the solver, i.e. the code under test. The
  *Measured* columns of section 4.3 and the statements of section 6 about rounds, bits and
  NOT_CONVERGED are of this kind;
- the certificates of the 12 ablation runs: they are omitted from the JSON because of their
  size, so for those runs only the planted data and the summary consistency are re-checked,
  and the statuses and bit sizes are reproduced by regeneration only;
- determinism beyond this interpreter version and machine.

Negative controls: 92 tampered certificates, each rejected with the expected error code,
including the five required ones (one SOS entry perturbed: SOS_RESIDUAL; a dual weight made
negative: DUAL_WEIGHT_NONPOSITIVE; a "witness" with non-negative value: WITNESS_NOT_NEGATIVE;
an enclosure with lo >= hi: ENCLOSURE_ORDER; an upper bound below the true threshold:
SOS_RESIDUAL, and SOS_WEIGHT_NONPOSITIVE when the forged decomposition is exact but uses a
negative weight), three polynomials with one non-integer coefficient that rounds toward zero
to the true one (POLYNOMIAL_NOT_INTEGER; listed polynomials are parsed as integers and never
rounded), and forged false certificates such as a feasible LMI with a zero-gain Farkas
certificate, a rational threshold presented as an irrational enclosure, a kernel vector in
the common kernel of `A` and `C`, and an ENCLOSURE relabelled EXACT_PRIMAL_DUAL. The control
harness has 2 self-checks: it fails on a mutation that changes nothing, and on a rejection
for a different reason than expected.

**The controls do not cover every gate.** *Measured* with `gate_sweep.py` (section 10): of the
174 `require` gates of `verify.py`, one at a time replaced by `True or (...)`, the removal of
84 is noticed by Part A on the committed certificate or by a negative control (83 by a
rejection, 1 by a crash of the mutated checker); 90 survive. 4 of the 90 are outside Part A
(control set-up, control harness, regeneration, which the sweep does not run). The other 86
include shape checks (matrix size and symmetry, dimensions), consistency checks of echoed
values (VALUE_MISMATCH, BITS_MISMATCH, SUMMARY), gates that share an error code with a second
gate that also rejects the same control (for example the two COMMON_KERNEL gates), and the
univariate isolating intervals. Six of them can never be noticed by a consistent forgery,
because their condition follows from gates that run before them: COMPLEMENTARITY (with both
bounds equal to `alpha*`, `sum_i y_i v_i^T G v_i = 0` with `G` PSD and `y_i > 0`), the first
BOUNDS_CROSSED (L1 and L2), and the four PLANTED_MISMATCH gates (the planted point and dual
give `alpha* = alpha0` by L3). The list of survivors is printed by `gate_sweep.py`; the
negative controls give no evidence about those gates.

## 6. Negative results and limits

- **Convergence of the cutting-plane loop to an exact optimum is not guaranteed and is not
  claimed.** The loop is an outer linear approximation in the manner of Kelley (1960) with an
  exact LP (Bland's rule, 1977); it stops at caps. Measured: with planted kernel entries up to
  45 the exact optimum, although rational and known, was reached on 5 of 18 development
  instances and 3 of 12 held-out instances; the other 13 and 9 ended as ENCLOSURE of width at
  most 1/1000.
- At target width 1/10^9 with 40 rounds, 5 of 9 instances ended NOT_CONVERGED
  (`max_rounds`); the certified gap at the stop was at most 10^-6 for K = 2 and at most 10^-3
  for K = 3.
- Ablation without witness rounding (`scale_cap` 0, `max_bits` 1000): 12 of 12 runs ended
  NOT_CONVERGED on `max_bits` after 3 to 6 rounds, with cut entries up to 1467 bits and LP
  points up to 6269 bits. The same seeds with rounding are EXACT_PRIMAL_DUAL with points of at
  most 92 bits.
- The simplest-rational endpoints are not always shorter than bisection endpoints: the sum
  `lo bits + hi bits` is smaller in 20 of 20 runs, but 1 single endpoint (130/73, 15 bits, against a
  12-bit bisection endpoint) uses more bits.
- For several parameters an irrational optimum is only enclosed; no defining polynomial is
  produced, except for binary forms with `a = (x^2 + y^2)^d` whose discriminant polynomial is
  not identically zero.
- The exact routes rely on a dual certificate supported on few integer vectors. Problems
  without an attained dual optimum, or with a duality gap, can at best end as ENCLOSURE or
  NOT_CONVERGED; none was constructed here.
- Sizes tried: matrices up to 4 x 4, K up to 3, forms of degree up to 6. Nothing is known
  from this work about larger sizes.
- `A` not positive semidefinite is refused (OUT_OF_SCOPE_A_NOT_PSD).
- The bit-size gate of the test (LP point at most 256 bits, cut entry at most 32 bits) was
  set after all measurements, including the held-out ones, had been seen. It is a regression
  gate, not a prediction. Its failing control is the ablation family.

## 7. Development record

The families with seeds 1-8 were used while the solver was written. The seeds 101 and above
are reported as held out: not run until the solver was frozen, with their results reported
as they came out. **This protocol is asserted, not evidenced by the history of this
repository**: `verge/lmi_lakatos.py` enters the history in a single commit that already
contains the held-out families, so the order of events cannot be checked from the repository.
After that run the changes to `verge/lmi_lakatos.py` were: comment wording, one attribute
rename, and the two large-coefficient pencil cases of section 4.2 (new inputs, solver
untouched). The held-out status counts, round ranges and bit sizes printed before and after
those changes were identical.

After an independent review the solver was changed again: an iterative
`simplest_rational_between` (the recursive one raised RecursionError for widths below about
10^-420), a report-only bisection baseline that continues until it isolates one root, the
record of every sub-search, an explicit result when `p*` is the zero form, and the label
`threshold_identification`. Every entry of the certificate that existed before these changes
is unchanged by them, apart from the new reporting fields (`sub_searches`,
`capped_sub_searches`, `threshold_identification`), the removed fields (the status of the
last sub-search, the output of `verge.lakatos.exact_rational_roots`) and `caps_fired` of the
`lam_box` 1 run, which now also names `face_rounds` (compared entry by entry against the
certificate before the review, once, outside the test). The seed sweep of C8 was run after
the review, on the changed solver.

## 8. Open obligations

1. No lemma of section 2 is Lean-checked. A kernel-checked version of L2 (and of L7, L8) would
   move C1 to PROVEN.
2. A termination or convergence statement for the loop, or a counterexample family.
3. An exactification step for rational optima that the LP-vertex and kernel-lift routes miss
   at the requested width (22 of 30 wide instances; 4 of 903 small-generator instances at
   width 1/1000).
4. A defining polynomial for irrational optima with K >= 1.
5. Forms in three or more variables (only upper bounds would follow).
6. At fd48e34 `verge.lakatos.exact_rational_roots` has the 10^9 cutoff (issue #4); it was not
   edited here. The certificate does not depend on it; the solver does import other helpers
   from `verge.lakatos` (exact LDL^T prover and refuter, determinant, interpolation), so a
   change of their output would change the certificate bytes and fail the regeneration check.

## 9. Prior art

The ingredients are classical and are cited above by name and year only: Sturm's theorem
(1829); the rational root theorem; Cauchy's root bound; the Stern-Brocot tree (Stern 1858,
Brocot 1861); Hilbert's theorem on nonnegative binary forms (1888); Farkas (1902); Kelley's
cutting-plane method (1960); Motzkin's form (1967); Bland's rule (1977); the Gram matrix
method (Choi, Lam and Reznick, 1995); weak duality for semidefinite programs (Vandenberghe and
Boyd, 1996).

A short web search (four queries: exact LMI solving, rational SOS decompositions, exact
rational cutting planes for SDP, LP cutting-plane methods for SDP) found related work; none
of it was compared with this result:

- Exact LMI solving: SPECTRA, a Maple library that decides emptiness of a spectrahedron or
  finds a point of minimal rank in exact arithmetic (Henrion, Naldi and Safey El Din,
  arXiv:1611.01947; Optimization Methods and Software 34(1), 2019). It uses Groebner bases and
  is aimed at small, possibly degenerate problems.
- Exact rational SOS certificates by rounding and projecting a numerical solution (Peyrl and
  Parrilo, Theoretical Computer Science 409, 2008), and hybrid numeric-symbolic exact SOS
  decompositions (Magron and Safey El Din, arXiv:1811.10062).
- LP cutting-plane methods for SDP in the manner of Kelley, with cuts from eigenvectors of
  negative eigenvalues (Krishnan and Mitchell, Optimization Methods and Software, 2006), in
  floating point.
- Exact rational cutting planes with verifiable certificates exist for mixed-integer
  programming (Cheung, Gleixner and Steffy, IPCO 2017; Eifler and Gleixner), not for SDP.

A cutting-plane loop for LMIs in exact rational arithmetic with integer-witness cuts, a
primal-dual certificate pair and simplest-rational brackets was not found in the searches
listed; that does not show it is absent from the literature.

## 10. Reproduction

    python3 -I -B results/m13-lmi-lakatos/verify.py
    python3 -I -B tests/test_lmi_lakatos.py
    PYTHONPATH=. python3 -B -m verge.lmi_lakatos --out results/m13-lmi-lakatos/certificate.json

The gate coverage of section 5 (slow: about an hour of wall-clock time on the 2-core machine
used; prints one JSON object with the counts and the surviving gates):

    python3 -I -B results/m13-lmi-lakatos/gate_sweep.py

The seed sweep of claim C8 (not part of the test; it printed the four lines `92 1 ENCLOSURE`,
`132 2 ENCLOSURE`, `164 2 ENCLOSURE`, `280 2 ENCLOSURE` and nothing else):

    PYTHONPATH=. python3 -B -c "
    from verge import lmi_lakatos as L
    for s in range(1, 302):
        for K in (1, 2, 3):
            i = L.planted_instance(s, K)
            r = L.solve_lmi_raw(i['A'], i['C'], i['N'])
            if r['status'] != 'EXACT_PRIMAL_DUAL': print(s, K, r['status'])"
