# Constant fields on the future sheet

We use $c=1$ and absorb charge over mass into $F$. The state is position
$x$ and four-velocity $u$, both time first. Write
$\eta=\operatorname{diag}(-1,1,1,1)$ and $Q(v)=v^T\eta v$. This reverses
the sign convention of `RelativisticVerge.lean` throughout.
The algebra works for $O^+(1,d)$. The emitted arrays and CSV schema
specialize it to $d=3$.

## What is learned

For each independent observation $(h,u,U)$, require $h>0$, both time
components positive and both squared norms exactly $-1$. Form columns
$w=h(U+u)/2$ and $z=U-u$. Solve $Fw=z$ for all rows, including redundant
constraints, by rational elimination. Reject rank below four, inconsistent
data or a generator with $F^T\eta+\eta F\ne0$. The spatial block acts
as $v\times B$ and the time-space entries are $E^T$. One trajectory can
fail to span four dimensions. The fixture has eight probes and the
first six suffice to predict the last two exactly. The input model is
discrete midpoint data. Samples of an arbitrary continuous solution need
not satisfy these equations at finite spacing.

The compiler separately selects a deployment step $h$. Set $A=hF/2$,

$$
C=(I-A)^{-1}(I+A),\qquad U=Cu,\qquad X=x+h(U+u)/2.
$$

Skewness gives $(I+A)^T\eta(I+A)=(I-A)^T\eta(I-A)$. The two factors
commute, so $C^T\eta C=\eta$. The determinants of $I\pm A$ agree by
transposition and conjugation by $\eta$, hence $\det C=1$.
Singular systems are rejected. A Lorentz matrix takes the connected
future unit sheet into one sheet. Checking $C_{00}\ge1$ at the rest
vector selects the future one. Tests exercise a singular pure boost and
a time-reversing Cayley map beyond that pole. The candidate also must
have $U^0>0$, $u^T\eta U<0$ and strictly timelike future displacement.
Indeed $Q(u+U)=-2+2u^T\eta U<0$. A time-orientation-preserving change
of coordinates conjugates both $F$ and $C$.

## Observables and canonical coordinates

* The two background field values are $B^2-E^2$ and $E\cdot B$.
  The latter is a pseudoscalar, unchanged by proper Lorentz transformations
  and sign-reversed under spatial reflection. Constancy of a prescribed
  field is a weak test. We additionally monitor $Q(Fu)$, which is
  conserved because $F$ commutes with $C$.
* The translation charges $K=u-Fx$ satisfy $K'-K=U-u-F(X-x)=0$.
  These are often called pseudomomenta. For canonical momenta write
  $f=\eta F$ and use the triangular gauge
  $A_i(x)=-\sum_{j>i}f_{ij}x^j$. Then $\partial_i A_j-\partial_j A_i=f_{ij}$.
  If $f_{ji}=0$ for all $j<i$, the coordinate is cyclic and
  $p_i=(\eta u)_i+A_i=\eta_{ii}K^i$ is conserved. In the fixture these
  are $p_0,p_1,p_3$. The remaining canonical component varies.
* In $(x,u)$ coordinates the canonical two-form and linear vector field
  have matrices
  $W=\left(\begin{smallmatrix}-\eta F&\eta\\-\eta&0\end{smallmatrix}\right)$
  and $G=\left(\begin{smallmatrix}0&I\\0&F\end{smallmatrix}\right)$.
  The product $WG$ is symmetric, so $G^T W+WG=0$. The full midpoint
  update is the Cayley transform of $hG/2$ and preserves $W$ by the
  same two-factor argument. Four rational matrix checks in
  `test_lorentz.py` exercise this identity.

## Exact replay and ranges

`model.h` stores $D>0$ and $H,N,M$ with $(h,F,C)=(H,N,M)/D$.
Each integer magnitude is at most $2^{28}$. The independent C check
recomputes skewness, orientation, $M^T\eta M=D^2\eta$, and

$$
2D^2(M-DI)=HN(M+DI).
$$

For `vg_exact_step` all positions and velocities use signed ticks at
a common positive scale $S$. The input, output and scale magnitudes are
bounded by $2^{40}$. A proposed floating endpoint must lie on the
selected grid. The integer replay then requires both shells to equal
$-S^2$, all cone checks, $DU=Mu$, $D(U-u)=N(X-x)$ and
$2D(X-x)=H(U+u)$. No division occurs in `check.h`. Worst matrix
products are bounded by $2^{88}$ and four-term dot products of
displacements by $2^{84}$. Intermediate products widen to signed
`__int128` before multiplication. A valid mathematical step may be
rejected when the grid or the floating proposal cannot represent it.

`vg_step` takes extended-precision states. It requires absolute shell
error at most $10^{-12}$ at both ends and the same local tolerance
on each component of the displacement and charge residuals. It bounds
$|x_i|\le2^{40}$ and $|u_i|\le1024$. A regression moves along the
kernel of $F$ at a large initial coordinate. Rounding can violate the
position equation there while leaving $K$ unchanged. In both APIs,
a failure leaves the output untouched. Neither finite precision nor a
fixed grid is invariant under arbitrarily large boosts.

## What the benchmark establishes

The recovered field has $E=(0,-3/4,0)$ and $B=(0,0,-5/4)$. It is a
boost of a unit magnetic rotation by $\beta=3/5$. Start from $x=0$,
$u=(3/2,1/2,0,1)$. At $h=2$ the Cayley angle $2\arctan(h/2)$ is a
quarter-turn. The grid uses $S=65536$. Four exact steps return $u$
and translate $x$ by $(15,9,0,8)$ in the kernel of $F$. Thus the
100,000-step endpoint follows by induction, independently checked
against all 100,000 C replays. The velocity cycle is deliberately
short. At $h=1/8$ the matrix has a denominator divisible by 257.
That second run measures floating drift on a separate trajectory.

The Cayley phase differs from the continuous rotation angle $h$.
Conservation alone gives no phase accuracy guarantee. On the rotating
component RK4 multiplies squared amplitude by $1-h^6/72+h^8/576$ per
step. The suite checks measured peak shell drift against the predicted
loss of the initial squared amplitude $1/4$.

The `max_abs_drift` array records shell, the two background field values,
$Q(Fu)$, four charges $K$, and four cyclic-momentum slots. The
noncyclic $p_2$ slot is unused and zero. Timing includes the same
observations in both methods and includes each controller's own checks.

## Three indefinite-signature obstructions

A massive velocity cannot be spacelike, null or past-directed. Those
input rejections are separate from the three indefinite-signature algebraic obstructions.
The rational tests exhibit all three.

1. For $v=(k,0,0,k)$, $Q(v)=0$ so the radial polynomial
   $aQ(v)+bQ(v)^2$ cannot identify stiffness.
2. The Gram determinant of $(3,0,0,0)$ and $(0,2,0,0)$ is $-36$.
   A Euclidean square root or clamp would lose information.
3. Arbitrarily large $k$ still gives zero radial energy. The test
   includes $10^{40}$. Zero energy cannot bound the state.

The runtime uses the strict unit shell and independent range checks.
It never turns a null ray into a rest state or treats a positive
Euclidean norm as a timelike certificate.
