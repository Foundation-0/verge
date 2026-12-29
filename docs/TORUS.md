# Certifying all periods

A slider chain can pass every test through period five and buckle at
period six. With a transverse tether of stiffness $7/50$, tensile
nearest neighbors of stress $3/5$ and compressed second neighbors of
stress $-1/4$, its symbol is

$$
K(k)=7/50+(6/5)(1-\cos k)-(1/2)(1-\cos 2k)
=(\cos k-3/5)^2-1/50.
$$

| Phase | $0$ | $\pi/2$ | $2\pi/3$ | $\pi$ | $\pi/3$ | $\arccos(3/5)$ |
|---|---:|---:|---:|---:|---:|---:|
| Energy at $v=1$ | 7/50 | 17/50 | 119/100 | 127/50 | −1/100 | −1/50 |

The minimizing unit phase is $(3+4i)/5$. It cannot have finite order,
since its sum with its inverse would be a rational algebraic integer
and $6/5$ is not an integer. At the sixth root the real trial
$u=(2,1,-1,-2,-1,1)$ gives $u^TK_6u=-3/25$ and Rayleigh quotient
$-1/100$. Exact inertia excludes every smaller period. A square array
with both sets of couplings and twice the tether stiffness passes the
entire mixed product of short phases. The trial $u_{i+j\bmod 6}$ on
the $6\times6$ array has energy $-36/25$. The [tests](../tests/test_symbol.py)
also check all rectangular periods with sides through five.

## Running the tests

Use Python 3.12 with NumPy 2, SciPy for the LP comparison, and a C11
compiler with checked 128-bit integers on Linux. The first C call
builds a temporary shared library. No GPU, external SDP solver or installed
Verge package is needed. From the repository root run

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2 WEIGHTS=0
bash tests/check_torus.sh
```

For individual decisions, import the two compilers directly.

```python
from fractions import Fraction as Q
from verge.gram import verify_gram
from verge.symbol import chain, symbol
from verge.torus import interval, sos
from verge.weyl import Weyl

bad = symbol(chain(1, Q(3, 5), Q(-1, 50)), 1)
print(interval(bad).failure)       # period, turns, real trial and energy
print(sos(bad).turns)              # (Fraction(1, 6),)
good = symbol(chain(1, Q(3, 5), Q(1, 50)), 1)
a, b = interval(good), sos(good, degree=2)
print(Weyl(good).replay(a.tree), verify_gram(good, b.proof))
```

### From bars to a statement about every supercell

[Assembly](../verge/symbol.py) expands each relative displacement
$e^{ik\cdot r}u_j-u_i$ against the same tangent block
$\kappa w dd^T+sI$ as the [fixed-period solver](STABILITY.md).
Each real rational block $C_r$ multiplies $e^{ik\cdot r}$, with
$C_{-r}=C_r^T$. The sine coefficients may be imaginary. The supported
chain has one vertical coordinate per cell and balanced opposite bars.
Their axial terms vanish for transverse motion. With stresses $ab,-a/4$
and unit material multiplier the tether weight $a(1-b)^2+t$ gives
$K=a(\cos k-b)^2+t$.

For a link of length $L$ and stress $s$, take $w=1+2|s|/L^2$.
The bar energy $w(\ell^2-L_0^2)^2/8$ at length $\ell=L$ realizes
this stress with $L_0^2=L^2-2s/w>0$. Its axial tangent
$wL^2+s$ is strictly positive even under compression. The study checks
both inequalities for every link and tether.

The discrete Fourier transform on any finite periodic quotient splits its
real quadratic form into these Hermitian sectors paired by conjugation.
Strict positivity everywhere on the compact torus therefore gives a
uniform gap and strict positivity for **every** finite supercell. The
dimension must stay fixed. Supports repeat in every cell, and any free
translations remain zero modes at the identity. For free frames use the
[gauge-aware finite tests and geometry-specific reductions](ZONE.md).

The converse fails. At $b=3/5,t=0$ each finite period is positive but the
irrational minimum is zero. There is no failing finite period to return.
A strictly negative minimum does give an open set containing rational
turns. A bounded search can still miss that set. Only `CERTIFIED_STABLE`
authorizes a release. `INCONCLUSIVE` includes exhausted searches and
unavailable lifts. A singular sample rules out strict positivity without
settling whether there is buckling elsewhere.

### Interval-Weyl proof

For each axis use $z=\eta (1+iu)/(1-iu)$, $-1\le u\le1$.
On the first axis $\eta=i$ covers $[0,\pi]$. On every other axis take
both $\eta=\pm1$. This leaves $2^{d-1}$ boxes since
$K(-k)=\overline{K(k)}$. Only simultaneous inversion is used.
Bisect coordinates cyclically in $u$. At dyadic centers all phase
products are rational complex numbers. The angular image need not be
symmetric about the sampled point. Because $|dk/du|=2/(1+u^2)\le2$,
a parameter half-width $h_j$ lies in the symmetric angular enclosure
of radius $H_j=2h_j$ about that point.

For one representative of each $\pm r$, put $A=C_r+C_r^T$ and
$D=C_r-C_r^T$. Its contribution is $A\cos\theta+iD\sin\theta$,
$\theta=r\cdot k$. Let $L_r=\max_i\sum_l(|A_{il}|+|D_{il}|)$.
On the realification of the Hermitian matrix the absolute row sum norm
bounds the spectral norm. In particular the second derivative in
$\theta$ has norm at most $L_r$. Taylor's formula along the segment from
the sampled point $c$ gives the rational bound

$$
\|K(k)-K(c)\|_2\le\Delta=
\sum_j H_j\|\partial_j K(c)\|_\infty+
\tfrac12\sum_r L_r\left(\sum_j |r_j|H_j\right)^2.
$$

Summing each derivative before taking norms preserves cancellations.
The [C11 search](../verge/weyl.c) applies shifted elimination with extra
headroom $\delta=2^{-38}(m+2n)(1+\|C_0\|_\infty+\sum_r L_r)$
for $m$ stored blocks including the constant and matrix order $n$.
This floating guard is a search heuristic. A positive result requires
[exact replay](../verge/weyl.py) of every leaf against
$K(c)-(\Delta+\delta)I$ using rational Sylvester elimination.
Weyl's inequality then gives strict positivity on the entire box.
No assumption about the accuracy of floating point is needed for acceptance.

Each tree uses one byte per node in preorder, 1 for a split and 0 for a
leaf. Replay rebuilds all roots, bounds, children and pivots. Missing
nodes, spare bytes and invalid shifts fail closed. The exact Python search
checks the same inequalities as it constructs the tree. The C search
accepts 1–3 axes, order up to 32, up to 4,095 frequency pairs, coordinate
shifts through 64 in magnitude and depth up to 48. Default depth is 40
and default node budget is 65,536.

### Independent proof and finite failures

[Gram construction and verification](GRAM.md) use separate coefficient
handling, exact LDL and an independent finite-phase algorithm. For the
chain, degree two attains every rational margin $0<\varepsilon<t$ with
one $3\times3$ Gram matrix. A matrix example in two variables has a
strict **degree-one gap of $\sqrt2-1$**, despite fitting the support.
Its degree-two gap is zero.

A period here means the common denominator of a wavevector in turns.
It is the index of the kernel of its character, equivalently the smallest
cyclic quotient carrying it. It need not equal the volume of the smallest
axis-aligned rectangle. [The interval solver's finite search](../verge/periods.py)
enumerates cyclic projections in increasing order and checks each whole
real quotient. It extracts a failing primitive frequency from the exact
trial by bounding cosine sums using Sturm recurrences. This proves
minimality even when a nearby rounded phase would have a larger period.
The Gram path instead tests leading minors at the roots themselves.
A nonpositive sector may be singular. The default chain limit is 32 and
the default multidimensional limit is 8, adjustable with `limit`.
The real search caps cyclic order at 256 and matrix order at 512.
The Gram phase search has [separate bounds](GRAM.md#exact-phase-search).

## Five hundred frustrated chains

This [controlled study](../studies/check_torus.py) is separate from the
earlier five-motif scan. For $i=0,\ldots,19$, $j=1,\ldots,25$ take
$b=(2i-19)/22$, $a=(i+j+2)/10$. For $j\le15$ choose
$t=-a(j\min(1,1-b)/23)^2$. For $j>15$ choose
$t=a((j-15)\min(1,1-b)/23)^2$. All tether weights are positive.
Negative $b$ makes both ranges compressive, with competing preferred
phases. This design fixes the unstable count at 300. The rates describe
this grid only.

| Test | Released | False stable | Of releases | Of 500 |
|---|---:|---:|---:|---:|
| 1 cell | 500 | 300 | 60.00% | 60.0% |
| 2 cells | 458 | 258 | 56.33% | 51.6% |
| 3 cells | 398 | 198 | 49.75% | 39.6% |
| 4 cells | 370 | 170 | 45.95% | 34.0% |
| All four | 339 | 139 | 41.00% | 27.8% |
| Interval-Weyl, C or Python | 200 | 0 | 0% | 0% |
| Gram, degree 2 | 200 | 0 | 0% | 0% |

Each finite screen checks its own real supercell. A four-cell test omits
third roots. Among its 170 misses, the least periods and counts are

| Period | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 19 | 20 | 21 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Cases | 31 | 42 | 20 | 23 | 14 | 10 | 8 | 11 | 3 | 1 | 2 | 1 | 1 | 1 | 1 | 1 |

Both paths agreed on every least failing period. For all 300 rejections
the real witness was checked on the original bars. For both compilers
**200/200** positive certificates replayed. A dense NumPy eigensolve on
8,193 angles from the original bar incidences agreed with every exact
sign and with the analytic minimum to within $10^{-6}$. This is a
numerical cross-check only.

One warm CPU run on an i9-11900H, Python 3.12.16 and NumPy 2.5.5 measured
the following times in ms per lattice. These include proof construction,
checking and finite failure recovery, excluding assembly of the common
input, compilation, the oracle and extra replay for the study. P95 uses
nearest rank. Bytes count the preorder proof or the full compact Gram
JSON on certified cases, excluding the input.

| Method | Median ms | P95 ms | Median bytes | P95 bytes |
|---|---:|---:|---:|---:|
| C search alone, including ctypes | 0.0221795 | 0.065829 | — | — |
| C with exact replay | 0.3662605 | 1.411702 | 20 | 45 |
| Exact Python subdivision | 0.5381415 | 1.809697 | 20 | 45 |
| Gram, degree 2 | 0.1232065 | 0.196477 | 118 | 139 |

### Near the stability threshold

For $a=1,b=3/5$ the critical tether stiffness is $4/25$ and $t$ is
the excess over it. [The gap study](../studies/weyl_gap.py) computes
the exact infimum of $t\ge0$ admitting a replayable tree at fixed depth.
For a leaf solve the affine shifted-pivot inequality for $t$. At a split
take the smaller of the leaf threshold and the maximum of both children's
thresholds. At depth 20 the result is
$29670972780440636330862413/410256336749750409733218368657008475$
(about $7.23\times10^{-11}$). Degree two Gram has zero threshold gap.
The following warm medians of five calls time proof search and replay,
excluding finite recovery. A failed search has no proof size.

| Excess $t$ | Weyl leaves | Weyl bytes | Weyl ms | Gram bytes | Gram ms |
|---|---:|---:|---:|---:|---:|
| $10^{-1}$ | 9 | 17 | 0.319002 | 86 | 0.108275 |
| $10^{-3}$ | 19 | 37 | 0.627453 | 100 | 0.108022 |
| $10^{-6}$ | 34 | 67 | 1.174172 | 121 | 0.116687 |
| $10^{-9}$ | 49 | 97 | 1.744625 | 142 | 0.120444 |
| $10^{-10}$ | 55 | 109 | 1.949604 | 149 | 0.120748 |
| $10^{-11}$ | — | — | 0.055762 | 156 | 0.124054 |

For the [two-variable matrix](GRAM.md#a-sharp-two-variable-obstruction)
at $m=5/4$, subdivision needed 248 leaves (494 bytes, 53.141190 ms).
Masked degree two used 656 bytes and 1.46 ms median at $\varepsilon=1/40$.
At $m=1+1/1024$, subdivision grew to 2,040 leaves (4,078 bytes,
446.902109 ms) versus 701 bytes and 6.48 ms for masked degree two.
Matrix subdivision times are individual runs. Numerical Gram search may
stall even for feasible lifts, and large covers or exact dense elimination
can be expensive.
