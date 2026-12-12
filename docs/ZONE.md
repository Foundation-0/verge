# When a finite phase grid suffices

Here a grid is exact if strict positivity on it implies strict positivity
at every phase, removing uniform translations at the identity for free
frames. That convention gives no uniform gap on an acoustic branch.
The statements below use the bars and stresses of the
[planar motifs](../verge/lattices.py) with positive stiffness multiplier
$\kappa$ and rise $h>0$.

| Geometry | Sufficient test or demonstrated miss |
|---|---|
| [Fully braced F3](F3.md) | Total parity sets the threshold |
| Affine Kagome | Identity alone suffices |
| Warren | The corner $(\pi,\pi)$ suffices |
| Triangular, re-entrant, braced square | Each can buckle between the short phases |
| Supported cubic truss | Four phases suffice for isotropic parameters. Unequal anchors can defeat them |

For a symbol affine in the independent variables $\cos k_j$, multilinear
interpolation expresses every value as a convex combination of corner
matrices. The argument extends to multi-affine dependence. Short bar
shifts alone give no such reduction. A diagonal has a phase sum or
difference and a multi-joint basis can introduce sine terms.

## Two exact planar reductions

In the Kagome cell each pair of joints has two opposite bars with the
same tangent matrix. Their total energy is $F(u)+F(Du)$, where $F$ uses
the three intra-cell bars and $D$ multiplies the three joint velocities
by $1,e^{-ix},e^{-iy}$ for phases $(x,y)$. Identity stability means $2F$
is positive except on uniform translations. Away from the identity the
only simultaneous translations of $u$ and $Du$ have $u=0$.

For Warren, eliminate the midpoint of the lower chord by averaging
its two neighbors. Write $s=\sin^2(x/2)$, $t=\sin^2(y/2)$ and
$D=\operatorname{diag}(1+4\kappa,1+4\kappa h^2)$. Congruence by
$D^{-1/2}$ on both remaining velocities and a phase change on the upper
one give the block form

$$
\begin{pmatrix}
(1-s)I+sW & -B\\
-B & (1-s)I+sU
\end{pmatrix},\qquad
B=\sqrt{(1-s)(1-t)}I\ \pm\sqrt{st}R,
$$

$$
W=I+2D^{-1}\operatorname{diag}(1+\kappa,1),\quad
U=I+4D^{-1}\operatorname{diag}(4\kappa-c,-c),\quad
R=\frac{4\kappa h}{\sqrt{\det D}}
\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

Indeed the four webs have diagonal sum $D$. Their signed off-diagonal
terms produce the sine product after factoring the common half phase.
The midpoint contributes $2s\operatorname{diag}(1+\kappa,1)$ before scaling.

At $(\pi,\pi)$ strict positivity is $U\succ RW^{-1}R$. For any lower and
upper velocities $u,v$, Cauchy–Schwarz bounds $|u^*Bv|^2$ by

$$
[u^*((1-s)I+sW)u]\,[v^*((1-t)I+tRW^{-1}R)v].
$$

The same inequality holds with $s,t$ exchanged. Since $W\succeq I$ and
$RW^{-1}R\preceq I$, use the displayed bound for $t\ge s$ and the
exchanged one for $t<s$. In both cases the product is at most the product
of the diagonal forms with $U$ replaced by $RW^{-1}R$. The strict
corner condition therefore gives positivity for $s>0$. When $s=0$ the
only zeros are translations at $t=0$.

## Planar misses with rational unit multipliers

Let $P=(99,20)/101$ and $Q=(24,7)/25$ denote cosine and sine pairs.
All three examples pass the **entire signed product** of
$\{0,\pm\pi/2,\pm2\pi/3,\pi\}$ yet each listed phase has one negative
complex direction. The first two use settings 42 and 6 of the earlier
[finite study](STABILITY.md#the-500-case-study). The square uses lower
stiffness than that schedule.

| Motif | $h$ | $c$ | $\kappa$ | Unit multipliers |
|---|---:|---:|---:|---|
| Triangular | 17/10 | 3/7 | 3/13 | $P,Q$ |
| Re-entrant | 3/2 | 1 | 11/13 | $(249999,1000)/250001,(143,24)/145$ |
| Braced square | 3/2 | 17/32 | 1/10 | $Q,P$ |

These phases are incommensurate. If $z$ is a root of unity, a rational
$z+z^{-1}$ is an integer since it is an algebraic integer. None of the
listed doubled cosines is integral. A negative trial here establishes an
open unstable neighborhood without locating the global minimizer.

## The cubic inverse-design family

For the [supported truss in Optifab #33](https://github.com/aska-physical/optifab/pull/33),
write $d_i=\mathbf 1-e_i$ and $w(d)=2-2\cos(k\cdot d)$. At common
prestress $t$ the symbol is

$$
\operatorname{diag}(a_i+2t)
+\sum_{i=1}^3 w(d_i)\left[-\frac t2 I+
 \left(\frac18+\frac t2\right)\frac{d_id_i^T}{2}\right]
+w(\mathbf 1)\frac{\mathbf 1\mathbf 1^T}{24}.
$$

The [test](../tests/test_zone.py) assembles the actual pinned pairs and
periodic links. A bar with force density $q$ and axial stiffness $b$
uses stress $q$ and weight $(b-q)/\|d\|^2$ at unit multiplier.

**Isotropic anchors.** For $a_i=a$ and $-1/4<t<a$, drop the nonnegative
body term and let the three face weights vary independently in $[0,4]$.
The resulting affine matrix is bounded below by the least eigenvalue at
the eight vertices. With zero, one, two and three active faces these
minima respectively equal

$$
a+2t,\qquad a,\qquad a-2t,\qquad a+1/4-3t.
$$

For up to two faces take a polarization perpendicular to the active
links. For three use $\sum_i d_id_i^T=I+\mathbf1\mathbf1^T$.
All four minima are attained even with the body term. Take respectively
$0$, $(-\pi/2,\pi/2,\pi/2)$ with polarization $(0,1,-1)$,
$(0,\pi,\pi)$, and $(\pi/2,\pi/2,\pi/2)$ with polarization $(1,-1,0)$.
Thus four phases are sharp here. At $a=1,t=7/16$ parity passes but
the final polarization has energy $-1/8$.

**Unequal anchors.** Set $t=1$, $g=1/10000$ and
$a=(65,65,25)/12+g\mathbf1$. All rest lengths are positive.
The original [Optifab checker](https://github.com/aska-physical/optifab/blob/16abaa677cfa2dfd6728613e0de782c64f09bea1/optifab/lattice.py)
reports 192 positive directions on the four-phase grid and releases this
design. The entire signed product above also passes. At equal phases $\theta$,
let $x=-\cos\theta$ and $v=(-1,-1,4)$. Substitution gives

$$
v^T K(\theta,\theta,\theta)v
=18g-x+\frac{161}{2}x^2+\frac43x^3.
$$

This is positive at the quarter turn and negative at
$(\cos\theta,\sin\theta)=(-640,102399)/102401$.
The face penalties change quadratically near the quarter turn while
the body term drops linearly. This example concerns the allowed family,
without making any inference about the 120 fitted designs.

Run the exact checks from the repository root with
`python3 -I -B tests/test_zone.py`. The grid checks include mixed
orders by testing cyclic quotients. For coordinates $p/n$ in turns, the
projection $m\mapsto p\cdot m\bmod n$ contains the requested character
and every multiple. The test uses whole real quotients so no floating
trigonometry or approximations of twelfth roots enter the proof.
