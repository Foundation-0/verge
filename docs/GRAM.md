# Rational trigonometric Gram certificates

For a real rational block at each integer shift, write
$K(k)=\sum_r C_r e^{ir\cdot k}$ with $C_{-r}=C_r^T$.
Nonsymmetric blocks allow imaginary entries in the Hermitian symbol.
[The compiler](../verge/gram.py) stacks $e^{-ip\cdot k}I$ in lexicographic
order over $p\in\{0,\ldots,g\}^d$ to form $\Phi$. A certificate consists of
the degree $g$, a rational $\varepsilon>0$ and a real symmetric rational $Q$.

The verifier tests *every* coefficient, including implicit zeros,

$$
\sum_{p-q=r} Q_{pq}= C_r - \mathbf{1}_{r=0}\varepsilon I,
$$

and checks that all pivots of its own exact $LDL^T$ factorization are positive.
Then $K-\varepsilon I=\Phi^* Q\Phi\succ0$ since $\Phi$ includes an identity
block. No subdivision or sampled eigenvalue enters the proof.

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

For general symbols the numerical search alternates eigenvalue clipping
with projection onto the coefficient equations. It rounds a normalized
candidate to a binary grid and corrects each coefficient sum rationally.
Only exact replay can accept it. The 480-step search can miss a feasible
lift. A failed search leaves stability undecided. The implementation limits
the Gram order to 512.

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
For $\varepsilon=(m-1)/10$, these are median times over five warm CPU calls
including replay (Python 3.12.16, NumPy 2.5.5, one BLAS thread). Sizes count
the compact JSON array of degree, margin and full matrix, with fractions
encoded as strings. A dash marks proven infeasibility. Timings on those
rows include the unsuccessful search.

| $m-1$ | Degree 1 ms | Bytes | Degree 2 ms | Bytes |
|---|---:|---:|---:|---:|
| 1/2 | 0.554183 | 356 | 2.397753 | 3862 |
| 1/4 | 10.214301 | — | 2.424835 | 3878 |
| 1/16 | 10.451294 | — | 2.636426 | 3931 |
| 1/64 | 10.640106 | — | 5.710546 | 4085 |
| 1/256 | 9.860822 | — | 4.856561 | 4084 |
| 1/1024 | 9.274909 | — | 7.906519 | 4373 |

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
