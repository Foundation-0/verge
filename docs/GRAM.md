# Rational trigonometric Gram certificates

For a real rational block at each integer shift, write
$K(k)=\sum_r C_r e^{ir\cdot k}$ with $C_{-r}=C_r^T$.
Nonsymmetric blocks allow imaginary entries in the Hermitian symbol.
[The compiler](../verge/gram.py) stacks $e^{-ip\cdot k}I$ over a
mask $\mathcal M_\nu\subseteq\{0,\ldots,g\}^d$ to form $\Phi_\nu$.
The original `Gram(g, epsilon, matrix)` uses one full box in lexicographic
order. With explicit `blocks`, each mask is a tuple of taps and `matrix`
holds one square matrix per mask. The order of taps fixes the row and column
order. Taps must be distinct across the nonempty masks.

Both verifiers require a rational $\varepsilon>0$, symmetry, strictly
positive $LDL^T$ pivots in **every** block and the coefficient identities

$$
\sum_\nu\sum_{p,q\in\mathcal M_\nu:\ p-q=r}(G_\nu)_{pq}
= C_r - \mathbf{1}_{r=0}\varepsilon I.
$$

The union of symbol support and all within-mask differences includes
both unsupported reads and implicit zeros. The resulting identity
$K-\varepsilon I=\sum_\nu\Phi_\nu^*G_\nu\Phi_\nu$ proves strict positivity
everywhere because every tap is a unit multiple of the identity.

## Choosing taps

The implementation adapts degree pressure and the infimal convolution
of tap profiles from OpenAI's *The extended Riemann hypothesis for
Dedekind zeta functions* (December 11, 2026, `r:bosech`, `r:PL`).
The following mask selection is specific to this stiffness problem.

* Reduce tap coordinates modulo two and group them by cosets of the
  binary span of the supported shifts. A difference between distinct
  cosets cannot be a supported frequency. Dropping all cross-coset
  blocks preserves coefficient sums, including zeros, and retains
  positive principal matrices.
* Charge each tap $p$ the centered total degree
  $f(p)=\sum_j|2p_j-g|$. For each nonconstant frequency minimize
  $f(p)+f(q)$ subject to $p-q=r$ and break ties by the cheaper endpoint.
  Keep the union of all minimizing pairs. This pruning can lose a
  feasible lift, so the compiler retries the full cosets on failure.
  `prune=False` skips the sparse attempt. For scalar separable squares
  the factors themselves specify the active axial taps.

The [three-dimensional study](TRUSSES.md) shows the masks and the
independent bar checks for BCC, octet and cubic cells.

## Finding a lift

For a chain with $K=a(\cos k-b)^2+t$, $a>0$ and $|b|\le1$, take
$v=(1/2,-b,1/2)^T$ and $Q=a vv^T+(t-\varepsilon)I/3$. Every rational
$0<\varepsilon<t$ works at degree two, so the threshold gap is zero.
Degree one cannot reproduce the second harmonic. The same construction
works for sums over independent axes. For endpoint minima, the code also
uses $1\pm\cos k=|1\pm e^{ik}|^2/2$ and $\sin^2 k=|1-e^{2ik}|^2/4$.

In one variable the matrix Fejér–Riesz factorization gives a Gram lift
at the polynomial degree for a strictly positive symbol. To get a strict
lift, reserve a small constant margin before factoring, then distribute
part of it on the Gram diagonal. The coefficient equations are rational,
so sufficiently close rational solutions remain positive definite.

For general symbols, search alternates eigenvalue clipping on each block
with one shared affine projection. Each matrix entry occurs in exactly
one scalar coefficient sum. For a fixed positive numerical candidate,
try $b=2,\ldots,40$ in order. Round to $2^{-b}\mathbb Z$, then distribute
each sum's residual uniformly over its entries in exact arithmetic.
For extreme input magnitudes the grid uses a power-of-two change of units.
The grid is inspired by the rounded component in `thm:robust-cut-rank` of
OpenAI's *Arithmetic tensor geometry* (December 11, 2026). The rational
correction can introduce non-dyadic denominators. The recorded `bits`
is the first successful depth for this candidate. It carries no claim
of global optimality and has no role in proving positivity.

Only exact replay can accept a candidate. A search can exhaust its 480
steps per mask without a certificate. This leaves stability undecided.
The compiler caps the full box order at 512. Replay caps the total
masked order at 512.

## Integer replay

`verify_gram_c(coeffs, cert)` builds [the C11 verifier](../verge/gram_verify.c)
once in a temporary directory with a compiler providing `__int128` and
checked arithmetic builtins. Python checks the entry types and row sizes
before packing signed 64-bit numerator and denominator pairs. C checks
the masks and lengths, clears all denominators and subtracts every block
entry at its actual signed shift. The complete residual array must vanish.

For the pivot test, move a sparsest active row and its matching column
to the front. With positive pivot $p$, replace a row with leading entry
$a$ by $p$ times that row minus $a$ times the pivot row. Each trailing
row remains a positive multiple of its rational Schur row. Removing its
integer content reduces growth. A binary gcd supplies the common factor.
A shift removes its power of two, and multiplication by the odd part's
inverse modulo $2^{128}$ recovers the known exact quotient. The quotient
fits since its magnitude cannot increase. These unsigned modular operations
are intentional. Every signed product and subtraction of certificate
values is checked for overflow.

The C return codes are 1 for acceptance, 0 for rejection and −1 for
a required exact Python replay. Out-of-range input words, excessive
workspace, and overflow during clearing, accumulation or elimination all
take the fallback path. The native workspace covers up to three axes,
4,096 input harmonics and $2^{20}$ scalar residual slots. No approximate
arithmetic contributes to either verdict.

## A sharp two-variable obstruction

Consider the test symbol

$$
K_m=m I+H,\qquad H=\begin{pmatrix}
-\cos x\cos y & \sin x\sin y\\
\sin x\sin y & \cos x\cos y
\end{pmatrix}.
$$

Its minimum eigenvalue over the torus is $m-1$ since
$H^2=(\cos^2x\cos^2y+\sin^2x\sin^2y)I\preceq I$, with equality at the
origin. Both degrees can represent **all** its harmonics.

At degree one, $C_{(1,1)}$ and $C_{(1,-1)}$ each fix one off-diagonal
block between opposite corners of the monomial square. The two pairs
are disjoint. Each such block $B$ satisfies $B^TB=I/8$, hence $B=sU$
with $s=\sqrt2/4$ and $U$ orthogonal. Positivity of its two-corner
principal block with diagonals $A,D$ on columns of $\binom{U}{-I}$ gives
$\mathrm{tr}(A+D)>4s$. Summing the two inequalities forces
$2(m-\varepsilon)>8s$. Conversely, choosing all diagonal blocks
$(m-\varepsilon)I/4$ and the remaining off-diagonals zero works whenever
$m-\varepsilon>\sqrt2$. The degree-one threshold gap is exactly
$\sqrt2-1$.

At degree two,

$$
2K_1=K_1^2+(\cos^2 x\sin^2 y+\sin^2 x\cos^2 y)I.
$$

These squared factors use frequencies in $\{-1,0,1\}^2$. Multiplying each
factor by a common unit monomial shifts its support into $\{0,1,2\}^2$.
The two scalar factors may also be multiplied by $i$ for real Fourier
coefficients. Distributing the remaining $m-1-\varepsilon>0$ on the Gram
diagonal gives a strict rational lift for rational data. The gap is zero.

Run [the comparison](../studies/gram_gap.py) with `python3 -I -B studies/gram_gap.py`.
For $\varepsilon=(m-1)/10$ all six degree-two cases use the four corners
and the center. Sizes count compact JSON including degree, margin,
matrices, masks and bit depth. The full-box baseline used 40 bits and
stored only degree, margin and matrix. At $m=5/4$ the proof shrank
**5.91×**. Only $m=3/2$ also admits degree one (264 bytes).

| $m-1$ | Full box bytes | Masked bytes | $b$ | Python replay µs | C replay µs |
|---|---:|---:|---:|---:|---:|
| 1/2 | 3862 | 656 | 4 | 236.7 | 23.2 |
| 1/4 | 3878 | 656 | 4 | 240.4 | 22.3 |
| 1/16 | 3931 | 659 | 6 | 244.2 | 23.6 |
| 1/64 | 4085 | 711 | 8 | 248.3 | 23.6 |
| 1/256 | 4084 | 698 | 4 | 257.6 | 24.9 |
| 1/1024 | 4373 | 701 | 4 | 252.3 | 24.9 |

Each time is the median of seven warm batches of twenty divided by twenty
on an Intel Core i9-11900H with Python 3.12.16 and NumPy 2.5.5. The C path
includes packing and any fallback. For $m=5/4$ the speedup was 10.8×.
Different numerical proposals can require different rounding depths.

## Exact phase search

When a lift fails, `first_bad_phase` can search by increasing common
denominator $N$ in turns, skipping reducible and conjugate tuples. It
clears denominators and computes the leading minors by cofactor expansion
in $\mathbb Z[z]/(z^N-1)$. Each minor is real at the $N$th roots of unity. Its
sign at $e^{2\pi i/N}$ decides the corresponding Sylvester condition.
This includes singular phases. The search supports up to three axes,
12 displacement coordinates, $N\le256$ and 100,000 grid points in total.
`first_negative_turn` specializes the search to scalar chains and skips
zeros by default. A scan without a witness only excludes those periods.

For $N>2$, set $u=2\cos(2\pi m/N)$ with $0<2m<N$. Machin's identity
$\pi=16\arctan(1/5)-4\arctan(1/239)$ and alternating-series bounds give
dyadic intervals for $u$. The recurrence $P_0=2$, $P_1=u$,
$P_{j+1}=uP_j-P_{j-1}$ gives $P_j=2\cos(2\pi jm/N)$. Twice the folded
minor is an integer polynomial in this basis. The derivative bound
$|P_j'|\le j^2$ follows from $|\sin(jk)|\le j|\sin k|$ and continuity.
Thus shrinking the interval determines each nonzero sign.

To detect exact zeros, $u$ is an algebraic integer of degree at most
$h=\lfloor(N-1)/2\rfloor$ since conjugate roots of unity occur in pairs.
Its conjugates lie in $[-2,2]$. If $B$ is twice the sum of absolute folded
coefficients, every conjugate of the polynomial value has magnitude at
most $B$. A nonzero value has absolute norm at least one, so magnitude
strictly below $B^{1-h}$ proves exact zero.
