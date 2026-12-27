# Supercell-Aliasing Phase Transition and Exact Critical Blind-Spot Depths for Mean-One Bloch Dispersion Curves

This monograph proves an exact one-sided supercell-aliasing phase transition for mean-one degree-`d` Bloch dispersion curves `p(q) = 1 + sum_{j=1}^d c_j cos(j q)` screened on finite commensurate supercell grids. It directly analyzes the continuous Bloch stability screening problem introduced in `Foundation-0/verge` (`K(q) = (cos q - 3/5)^2 - 1/50`, which passes all periods `1..5` yet buckles at period `6`).

## 1. Setup and Screen Definitions

Identify any even trigonometric polynomial of degree `<= d` and mean `1` with its Chebyshev representation on `t = cos q in [-1, 1]`:

```text
p(t) = 1 + sum_{j=1}^d c_j T_j(t),     T_0(t) = 1,  T_1(t) = t,  T_{n+2}(t) = 2 t T_{n+1}(t) - T_n(t).
```

A mean-zero polynomial of degree `<= d` has the form `h(t) = sum_{j=1}^d c_j T_j(t)`. For any nonempty finite set of positive integer periods `P_set`, define the folded cosine screen

```text
S(P_set) = { cos(2 pi r / m) : m in P_set, 0 <= r <= floor(m / 2) } subset [-1, 1].
```

Say `p` passes `P_set` if `p(t) >= 0` for all `t in S(P_set)`. Define the worst blind-spot depth over all mean-one degree-`d` polynomials passing `P_set`:

```text
Delta(d, P_set) = sup { -min_{t in [-1, 1]} p(t) : deg(p) <= d, c_0(p) = 1, p|_{S(P_set)} >= 0 }.
```

We compare three screening policies: the cumulative period screen `{1, ..., P}`, the two-period adjacent screen `{P - 1, P}`, and the single-period screen `{P}`.

## 2. Theorem Z1-B.1: Exact Supercell-Aliasing Phase Transition (`P >= d + 2` vs `P >= 2 d`)

**Theorem Z1-B.1.** Let `d >= 1` and `P >= 1`.

1. **Degree `d = 1`:** For `P = 1`, `Delta(1, {1}) = infinity` via `1 + lam cos q`. For every `P >= 2`, both cumulative `{1..P}` and adjacent `{P - 1, P}` screens contain `-1` (since one of `P - 1, P` is even) as well as `+1`, forcing `Delta(1, {1..P}) = Delta(1, {P - 1, P}) = 0` via `p(t) = ((1 + t)/2) p(1) + ((1 - t)/2) p(-1) >= 0`. For a single period `{P}`, `Delta(1, {P}) = 0` for even `P >= 2`, whereas for odd `P >= 3` the screen omits `-1` and has smallest node `-cos(pi / P)`, yielding finite positive depth `Delta(1, {P}) = sec(pi / P) - 1 > 0`. For example, at `P = 3`, `p(t) = 1 + 2 t` passes `S({3}) = {1, -1/2}` yet hits `p(-1) = -1` (`Delta(1, {3}) = 1`), and at `P = 5`, `Delta(1, {5}) = sqrt(5) - 2`.
2. **Cumulative and adjacent-pair threshold (`d >= 2`):** Both `Delta(d, {1..P})` (`P >= 1`) and `Delta(d, {P - 1, P})` (`P >= 2`) are finite **if and only if `P >= d + 2`**.
3. **Single-period threshold (`d >= 2`):** `Delta(d, {P})` is finite **if and only if `P >= 2 d`**. Adding just the single adjacent period `P - 1` cuts the required maximum supercell period nearly in half (`2 d -> d + 2`).
4. **General two-period sufficiency (`d >= 2`):** For any two periods `{a, b}` with `a > d`, `b > d`, and `floor(a / 2) + floor(b / 2) - floor(gcd(a, b) / 2) >= d`, the blind-spot depth `Delta(d, {a, b})` is constructively finite.

**Proof of Supercritical Finiteness.** Fix any period `m > d`. On the primitive `m`-th root-of-unity orbit `(C_r, S_r) = (cos(2 pi r / m), sin(2 pi r / m))`, cosine product-to-sum gives `(1 - C_j) sum_{r=0}^{m-1} T_j(C_r) = 0` for every `1 <= j < m`. Since `C_j != 1`, exact discrete Chebyshev quadrature holds: `sum_{r=0}^{m-1} T_j(C_r) = 0`, so every mean-one polynomial `p` of degree `<= d` satisfies `sum_{r=0}^{m-1} p(C_r) = m`, and every mean-zero polynomial `h` satisfies `sum_{r=0}^{m-1} h(C_r) = 0`.

For any two periods `a, b >= 1` with `g = gcd(a, b)`, two folded angles `r / a` and `s / b` in `[0, 1/2]` coincide if and only if they belong to the common divisor grid `S({g})`. Since `|S({m})| = floor(m / 2) + 1`, inclusion-exclusion gives the exact union cardinality

```text
|S({a, b})| = floor(a / 2) + floor(b / 2) - floor(gcd(a, b) / 2) + 1.
```

For adjacent periods `{P - 1, P}` (`P >= 2`, `gcd(P, P - 1) = 1`), this simplifies identically to `|S({P - 1, P})| = P`. When `P >= d + 2`, both `P - 1 > d` and `P > d`, so quadrature is exact on both grids and `|S({P - 1, P})| = P >= d + 2 > d`.

Now let `p` be any mean-one polynomial of degree `<= d` passing `S({P - 1, P})`. Quadrature nonnegativity gives `0 <= p(x) <= P` at every node `x in S({P - 1, P})`. Pick any `d + 1` distinct nodes `x_0, ..., x_d in S({P - 1, P})`. Exact Lagrange interpolation expresses `p(t) = sum_{i=0}^d p(x_i) L_i(t)` with `L_i(t) = prod_{k != i} (t - x_k) / (x_i - x_k)`.

Consequently, for every `t in [-1, 1]`, `-p(t) <= P sum_{i=0}^d |L_i(t)| <= P sum_{i=0}^d prod_{k != i} (2 / |x_i - x_k|) < infinity`. This constructive algebraic bound requires zero compactness. The exact same argument applies to `{P}` when `P >= 2 d` (`|S({P})| = floor(P / 2) + 1 >= d + 1`) and to `{a, b}` under the general two-period condition. For mean-zero `h >= 0` on the screen, quadrature forces `h = 0` at `>= d + 1` distinct nodes, hence `h == 0` identically. QED.

## 3. Theorem Z1-B.2: Closed-Form Subcritical Infinite-Depth Witnesses

**Theorem Z1-B.2.** Every subcritical regime exhibits an explicit closed-form mean-zero polynomial `h` of degree `<= d` that is nonnegative on the screen and strictly negative at an unscreened point, forcing `Delta = infinity` via `p_lam = 1 + lam h` (`lam -> infinity`):

1. **Single-period subcritical blow-up (`d >= 2`, `1 <= P <= 2 d - 1`):**
   - For `1 <= P <= d`: take `h(t) = T_P(t)` (`h(cos(2 pi r / P)) = +1 >= 0`, `h(cos(pi / P)) = -1 < 0`).
   - For `d + 1 <= P <= 2 d - 1`: take `h(t) = T_d(t) - T_{P - d}(t)`. Since `1 <= P - d < d`, `h` is nonzero and mean-zero of degree `d`, yet `cos(2 pi d r / P) = cos(2 pi (P - d) r / P)` makes `h` vanish identically at every node of `S({P})`.
2. **Cumulative subcritical blow-up (`d >= 2`, `1 <= P <= d + 1`):**
   - For `P = 1`, take `h(t) = T_1(t) = t`. For `P = 2`, take `h(t) = T_2(t) = 2 t^2 - 1`.
   - For every `3 <= P <= d + 1` with `phi = 2 pi / P`, define the degree-`(P - 1)` mean-zero Farey kernel:

```text
w_P(q) = -sum_{k=1}^{P-1} sin(k phi) cos(k q) = sin(phi) (1 - cos(P q)) / (2 (cos phi - cos q)).
```

Then `w_P(0) = 0`, `w_P(phi) = 0` (removable `0 / 0` value supplied by the finite sum), `w_P(q) >= 0` for all `q in [phi, pi]` (covering every node of `S({1..P})`), and `w_P(q) < 0` strictly on the open arc `(0, phi)` (e.g., `w_P(pi / P) < 0`).

**Proof.** Expanding `2 (cos phi - cos q) (-sum_{k=1}^{P-1} sin(k phi) cos(k q))` via `2 cos q cos(k q) = cos((k+1)q) + cos((k-1)q)` and `2 cos phi sin(k phi) = sin((k+1)phi) + sin((k-1)phi)` telescopes identically to `sin(phi) (1 - cos(P q))` whenever `sin(P phi) = 0` and `cos(P phi) = 1`.

Every nonzero folded rational node `r / m` (`1 <= m <= P`, `1 <= r <= floor(m / 2)`) satisfies `m <= r P`, so `r / m >= 1 / P` (`2 pi r / m >= phi`) and `cos(2 pi r / m) <= cos phi`. With `sin phi > 0` and `1 - cos(P q) >= 0`, this yields `w_P(q) >= 0` on all of `S({1..P})`. Conversely, on `(0, phi)` we have `cos phi - cos q < 0` and `1 - cos(P q) > 0`, giving `w_P(q) < 0`.

Concrete pure-rational witnesses confirm the first two cases directly: for `P = 3` (`d >= 2`), `h_3(t) = T_2(t) - T_1(t) = 2 t^2 - t - 1` vanishes at `t = 1, -1/2`, equals `2` at `t = -1`, and hits `-9/8` at `t = 1/4`. For `P = 4` (`d >= 3`), `h_4(t) = T_3(t) - T_1(t) = 4 t^3 - 4 t` vanishes at `t = -1, 0, 1`, equals `3/2` at `t = -1/2`, and hits `-3/2` at `t = 1/2` (period `6`). QED.

## 4. Theorem Z1-B.3: Exact Universal Degree-2 Blind-Spot Depth Law

**Theorem Z1-B.3.** Let `p(t) = 1 + c_1 t + c_2 (2 t^2 - 1)` be any mean-one degree-2 polynomial.

1. **Universal gap dual identity:** For all `a, b, t` in any commutative ring,
   ```text
   (b - a)(2 a b + 1) p(t) + 2(b - a)(b - t)(t - a) = (b - t)(2 b t + 1) p(a) + (t - a)(2 a t + 1) p(b).
   ```
2. **Exact closed-form depth for every screen containing `{-1, 0, 1}`:** Let `S = {-1 = x_0 < x_1 < ... < x_m = 1}` be any finite screen containing `{-1, 0, 1}` (in particular, `{1..P}` for every `P >= 4` and `{P - 1, P}` whenever `4 | P` or `4 | (P - 1)`). Then
   ```text
   Delta(2, S) = max_{0 <= i < m} (x_{i+1} - x_i)^2 / (2 (2 x_i x_{i+1} + 1)),
   ```
   attaining the local gap bound `-(b - a)^2 / (2 (2 a b + 1))` on each gap `[a, b] = [x_i, x_{i+1}]` via `p_{a,b}(t) = 2 (t - a)(t - b) / (2 a b + 1)` at midpoint `t* = (a + b)/2`, and attaining the global depth `Delta(2, S)` on any maximizing gap.
3. **Exact degree-2 benchmarks:**
   - `P = 4` (`{1..4}` and `{4}`): `Delta = 1/2`, attained by `1 - 2 T_1 + T_2 = 2 t (t - 1)` at `t = 1/2` (period `6`).
   - `{4, 5}`: `Delta = phi_g^2 / 8 = (3 + sqrt(5))/16 = 0.3272542486...`, attained by `2 t^2 + phi_g t` at `t = -phi_g / 4`.
   - `{1..5}`: `Delta = 5 (sqrt(5) - 2) / 8 = 0.1475424859...`, attained by `2 (phi_g - 1)(t - 1)(t - 1/(2 phi_g))` at `t = (3 + sqrt(5))/8`.
   - `{1..6}`: `Delta = 1/8 = 0.125`, attained by `1 + T_1 + T_2 = 2 t (t + 1/2)` at `t = -1/4`.
4. **Connection to `Foundation-0/verge`:** The signature Bloch chain `K(q) = (cos q - 3/5)^2 - 1/50` has exact mean `21/25`. Its mean-one normalization `p_verge(t) = (25/21) K(q) = 1 - (10/7) T_1(t) + (25/42) T_2(t)` passes all nodes of `{1..5}`, buckles at period `6` with `p_verge(1/2) = -1/84 < 0`, and reaches global minimum `-1/42` at `t = 3/5`, lying strictly inside the exact `{1..5}` envelope `5(sqrt(5) - 2)/8`.

**Proof.** Expanding both sides of the universal dual identity verifies equality identically in `Z[c_1, c_2, a, b, t]`. Because `0 in S`, every adjacent gap `[a, b] = [x_i, x_{i+1}]` satisfies either `-1 <= a < b <= 0` or `0 <= a < b <= 1`. Hence `a b >= 0`, `a t >= 0`, and `b t >= 0` for all `t in [a, b]`, making `(b - a)(2 a b + 1) > 0`, `(b - t)(2 b t + 1) >= 0`, and `(t - a)(2 a t + 1) >= 0`.

Since `p(a) >= 0` and `p(b) >= 0`, the identity gives `p(t) >= -2 (b - t)(t - a) / (2 a b + 1) >= -(b - a)^2 / (2 (2 a b + 1))` using `4 (b - t)(t - a) = (b - a)^2 - (2 t - a - b)^2 <= (b - a)^2`. Conversely, `p_{a,b}(t) = 2 (t - a)(t - b) / (2 a b + 1)` has mean `2 (1/2 + a b)/(2 a b + 1) = 1`, is nonnegative at every `x in S` (since `S` contains no points inside `(a, b)`), and hits `-(b - a)^2 / (2 (2 a b + 1))` at `(a + b)/2`. QED.

## 5. Theorem Z1-B.4: Exact Cubic Critical Depths and `{1..5}` vs `{4, 5}` Separation (`d = 3, P = 5`)

**Theorem Z1-B.4.** At the critical degree-3 threshold `P = d + 2 = 5`, set `phi_g = (1 + sqrt(5))/2`, `c_{5,1} = cos(2 pi / 5) = 1 / (2 phi_g) = (sqrt(5) - 1)/4`, and `c_{5,2} = cos(4 pi / 5) = -phi_g / 2 = -(sqrt(5) + 1)/4`.

1. **Exact `{1..5}` extremal cubic and critical depth:** Over all mean-one degree-3 polynomials passing `{1..5}`, the worst blind-spot depth is attained by the factored golden-ratio cubic
   ```text
   p*_{1..5}(t) = 2 (2 phi_g t - 1)(t^2 - 1) = 1 - phi_g T_1(t) - T_2(t) + phi_g T_3(t),
   ```
   at `t*_{1..5} = (1 + r_1) / (6 phi_g)` (`r_1 = sqrt(1 + 12 phi_g^2) = sqrt(19 + 6 sqrt(5))`), with exact algebraic depth
   ```text
   Delta(3, {1..5}) = ((1 + 12 phi_g^2) r_1 - (36 phi_g^2 - 1)) / (27 phi_g^2) = 1.291822066433...,
   ```
   bracketed strictly by `12918220/10000000 < Delta(3, {1..5}) < 12918221/10000000` (attaining `p*_{1..5}(69/100) < -12918/10000` and obeying `p(t) >= -13/10` everywhere on `[-1, 1]`).
2. **Exact `{4, 5}` extremal cubic and strict separation:** Over `{4, 5}` alone, the worst blind-spot depth is attained by
   ```text
   p*_{4,5}(t) = 2 phi_g^2 t (1 - t)(2 t + phi_g) = 1 + (phi_g - 1) T_1(t) + T_2(t) - phi_g^2 T_3(t),
   ```
   at `t*_{4,5} = (1 - r_2) / (6 phi_g^2)` (`r_2 = sqrt(1 + 6 phi_g^5) = sqrt(34 + 15 sqrt(5))`), with exact algebraic depth
   ```text
   Delta(3, {4, 5}) = ((1 + 6 phi_g^5) r_2 - (1 + 9 phi_g^5)) / (27 phi_g^4) = 2.454670401833...,
   ```
   bracketed strictly by `24546704/10000000 < Delta(3, {4, 5}) < 24546705/10000000` (`p*_{4,5}(-46/100) < -24546/10000`). Period `3` cuts off `p*_{4,5}` because `p*_{4,5}(-1/2) = -(3/2) phi_g < 0`, yielding the strict separation `Delta(3, {1..5}) < 13/10 < 24/10 < Delta(3, {4, 5})`.

**Proof.** For any nonsingular triple of screen nodes `x_1 < x_2 < x_3` (having invertible Chebyshev moment matrix `(T_k(x_i))_{1 <= k, i <= 3}`, excluding singular triples such as `(-1, 0, 1)`), solving `sum_{i=1}^3 alpha_i(t) T_k(x_i) = T_k(t)` (`k = 1, 2, 3`) gives the exact identity `p(t) + (alpha_1 + alpha_2 + alpha_3 - 1) = sum_{i=1}^3 alpha_i(t) p(x_i)` over `Q(sqrt(5))[t]`. On every gap `[a, b]` of `{1..5}` (`5` gaps) and `{4, 5}` (`4` gaps), an explicit nonsingular 3-node triple yields nonnegative cubic Bernstein coefficients `B_0, B_1, B_2, B_3 >= 0` for all three multipliers `alpha_i(t)` on `[a, b]`.

On the four non-dominant gaps of `{1..5}` (`[-1, c_{5,2}]`, `[c_{5,2}, -1/2]`, `[-1/2, 0]`, `[0, c_{5,1}]`), the Bernstein upper bounds on `alpha_1 + alpha_2 + alpha_3 - 1` are all `<= 1/2`. On the dominant gap `[c_{5,1}, 1]`, the triple `(-1, c_{5,1}, 1)` satisfies `alpha_1 + alpha_2 + alpha_3 - 1 == -p*_{1..5}(t)` identically, proving `p(t) >= p*_{1..5}(t)` pointwise. Exact cubic factorization gives

```text
p*_{1..5}(t) - p*_{1..5}(t*_{1..5}) = 4 phi_g (t - t*_{1..5})^2 (t + 2 t*_{1..5} - 1/(2 phi_g)) >= 0
```

for all `t in [c_{5,1}, 1]`. Identically, on `{4, 5}`, the triple `(c_{5,2}, 0, 1)` on `[c_{5,2}, 0]` satisfies `alpha_1 + alpha_2 + alpha_3 - 1 == -p*_{4,5}(t)` pointwise, and exact factorization gives

```text
p*_{4,5}(t) - p*_{4,5}(t*_{4,5}) = 4 phi_g^2 (t - t*_{4,5})^2 (1/(2 phi_g^2) - 2 t*_{4,5} - t) >= 0
```

for all `t in [c_{5,2}, 0]`, while the other three gaps have Bernstein upper bounds `<= 2.07 < 2.4546`. QED.

## 6. Prior-Art Positioning and Scope Boundaries

This work builds on classical baselines in coprime sampling and trigonometric approximation: Vaidyanathan and Pal (*IEEE Trans. Signal Processing* 59(2):573-586, 2011, DOI `10.1109/tsp.2010.2089682`) for coprime difference-coarray sampling, Marcinkiewicz-Zygmund equispaced inequalities, Fejer-Riesz nonnegative trigonometric factorization, Landau-Revesz cosine-polynomial bounds, and Turan/Beurling-Selberg extremal trigonometric kernels.

All Lean formalizations (`lean/`, `9` modules + root file, `5,238` LOC, `393` theorems, `0` `Classical.choice`, `0` `sorryAx`, `0` `set_option`, `0` `macro`) are proved over ordered commutative rings (`ORing K`, with `Int`, rebuilt choice-free `Rat`, and `Q(sqrt(5))` verified instances). Four explicit formalization boundaries apply:

1. **Conditional `CosModel` thresholds:** The three `iff` threshold theorems (`single_threshold_iff`, `adjacent_threshold_iff`, `cumulative_threshold_iff`) are proved conditionally on a `CosModel` structure providing a strictly decreasing cosine map on `[0, 1/2]` and matching root-of-unity orbits at every period. Real trigonometry satisfies `CosModel`, whereas Lean verifies concrete partial models (such as periods `1, 2, 3, 4, 6` over `Rat` and period `5` over `Q(sqrt(5))`) without constructing transcendental `cos` and `sin`.
2. **Cubic depth square roots:** Exact algebraic cubic depth formulas in `DegreeThreeExact.lean` assume elements `r_1` with `r_1^2 = 1 + 12 phi_g^2` and `r_2` with `r_2^2 = 1 + 6 phi_g^5` (not in `Q(sqrt(5))`), proving strict brackets including `Delta(3, {1..5}) < 12918221/10000000 < 13/10`. Without square-root assumptions, `DegreeThreeExact.lean` proves `10 p(t) + 13 >= 0` and `10 p*_{4,5}(-1/2) < -24` over `Q(sqrt(5))`, directly certifying `Delta(3, {1..5}) <= 13/10 < 24/10 < Delta(3, {4, 5})`.
3. **Choice-free `Rat` and constructive Lagrange bound:** Because core Lean's `Rat` operations invoke `Classical.choice`, `BlochSupercell/Scalars.lean` defines choice-free rational arithmetic (without proving equivalence to core's `Rat`). Constructive finite depth bounds use the algebraic majorant `1 + w^2` in `lagrangeBound` (alongside `lagrange_lower_boundW` for arbitrary valid majorants).
4. **Degree-2 benchmark screens and uniqueness:** Lean proves the universal gap dual bound, per-gap attainment, and every benchmark screen (`{4}`, `{1..4}`, `{4, 5}`, `{1..5}`, `{1..6}`, and `Foundation-0/verge`), without packaging a single list-max formula over arbitrary screens or proving uniqueness of extremal polynomials.
