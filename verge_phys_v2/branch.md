# Choosing the root of an implicit step

`branch.h` takes principal coordinates for the Euler top and `(q,p)` in a
fixed Cartesian frame for the orbit. Call `top_step(x,h,out,&cert)` with
three long doubles per vector or `orbit_step(x,h,out,&cert)` with six.
On `BRANCH_OK`, the output and `branch_cert` are committed. In-place updates
are supported. A `FAULT_BRANCH_JUMP` leaves both buffers untouched. This
implementation chooses rejection whenever a proof fails, including
degenerate projections, a failed solve or invalid input. It accepts finite
states of maximum magnitude 8 and steps in $(0,4]$ subject to the tests below.

The top uses implicit midpoint with $A=(1,2,4)$ or $(1,3/2,7/2)$ under
`BRANCH_ALT_TOP`. The orbit uses a symmetric discrete gradient with
$(a,b)=(2,1)$ or $(3/2,7/4)$ under `BRANCH_ALT_ORBIT`. Both fit the form
$Y=F_h(Y)=x+h g(x,Y)$ with $m=(x+Y)/2$.

| Family | $g(x,Y)$ |
| --- | --- |
| Top | $m\times A m$ |
| Orbit | $(m_p,-(a+b(\|q\|^2+\|Q\|^2))m_q)$ |

The separate polynomial certificates establish conservation at exact
roots. The argument below establishes which local root the solver follows.
No general symplecticity claim is made for a noncanonical top or a quartic
discrete gradient.

## Sheet and winding

For the top, $D=2H-A_2 C=2z^2-(A_2-A_1)x^2$ is invariant. A negative
value excludes $x=0$ and locks the sign of $x$. A positive value locks
$z$. In the first case use the ordered projection $(y,z)$, whose signed
angular speed has the sign of $x$ since $y\dot z-z\dot y =
x((A_2-A_1)y^2+(A_3-A_1)z^2)$. In the second case use $(x,y)$ with
angular speed of sign $-z$. For the orbit, use the cyclic projection of
$q$ whose corresponding $q\times p$ component has the largest certified
lower bound on absolute magnitude. Its sign fixes the winding.

Let $s$ be the projected maximum magnitude, reduced for the top to at
most the magnitude of the locked coordinate. Require $s\ge 2^{-100}$.
Set $R=s/4$. All vectors in the closed sup-norm ball of radius $R$ about
the initial state project into the same open half-plane. Indeed, if the
initial projected maximum is $v$, the projected dot product is at least
$v^2-2vR>0$. A continuous path there cannot complete a winding. The
runtime independently checks the dot product, the oriented determinant,
and the top sheet or orbit angular-momentum signs over an enclosure of
the candidate and the exact implicit root. Every required sign must be
strict, including that of $D$ at both top endpoints.

## Contraction and the continuous branch

Use $B=\|x\|_\infty+R$. On the ball, bounds on $\|g\|_\infty$,
$\|D_Yg\|_\infty$ and $\|D^2 f\|_\infty$ for $f(x)=g(x,x)$ are

| Family | $M$ | $L$ | $K$ |
| --- | --- | --- | --- |
| Top | $3B^2$ | $3B$ | $6$ |
| Orbit | $(a+6bB^2)B$ | $a/2+9bB^2$ | $36bB$ |

For the orbit the $Y$ derivative of the scalar stiffness has row sum
at most $6bB$. Its contribution to the force derivative is at most
$6bB^2$, added to half the stiffness. The continuous force Hessian
acting on unit sup-norm vectors $u,v$ has terms
$-4b((u\cdot v)q+(q\cdot u)v+(q\cdot v)u)$, giving the stated $K$.
For both families $\|D^2_{YY}g\|\le K/2$ by differentiation, and
symmetry gives $Df(x)=2D_Y g(x,x)$.

Require $hM\le R$ and $\rho=hL\le 1/2$. Then $F_t$ is a self-map and
contraction throughout $0\le t\le h$. Its unique fixed point in this ball
varies continuously from $x$, with displacement bounded by $tM$. This
proves local uniqueness even if other roots exist outside the ball.
The continuous ODE stays inside as well by the speed bound up to first
exit. The runtime checks each Picard iterate against $hM$. The accepted
Euclidean chord has upper bound $r_{\rm sheet}(h)=3hM$, since both
dimensions have square root below 3. C uses outward bounds throughout.

If $e$ bounds $\|F_h(y)-y\|_\infty$, the distance to the exact root in
Euclidean norm is at most $3e/(1-\rho)\le 6e$. The runtime computes
this residual independently by interval arithmetic and requires
`root_error_l2` at most $10^{-15}$. Arithmetic assumes IEEE binary
extended precision with gradual underflow and ordinary rounding.
`nextafterl` widens each endpoint or upper bound. Constants are dyadic,
the box bounds exclude overflow and ambiguous signs fail closed.

## Local flow error

Compare both solutions with $x+h f(x)+h^2 Df(x) f(x)/2$. In sup norm the
ODE remainder is bounded by $h^3(KM^2+4L^2 M)/6$, from the third time
derivative. For the discrete root $x+\delta$, use
$\|\delta-hf(x)\|\le h^2 LM$ and Taylor expand $g(x,x+\delta)$.
The discrete remainder is bounded by $h^3(L^2 M+KM^2/4)$.
Adding the bounds, rounding up the constants and converting to Euclidean
norm gives the implemented one-step bound

$$
\texttt{flow\_error\_l2}=\texttt{root\_error\_l2}
 + hM\left(6\rho^2+\tfrac32 h K h M\right).
$$

This is local to the supplied initial state. Long-run phase error can
accumulate. The test measures trajectory error separately against RK4.

## Regression

The two legacy Newton corrections from $(-2,1,1)$ at $h=2$ yield
$(2,1,1)$, satisfying the midpoint equations exactly because the first
midpoint coordinate vanishes. Both states have $2H=10$ and $C=6$,
but $D=-2$ forbids this sign change. Refined RK4 gives a measured
distance of 4.106240948313 to the spurious root. The solver rejects
all five requested steps for the top and for the orbit with the same
$q$ and $p=(0,1,0)$. Even $h=0.1$ violates ball inclusion in each case.

Nontrivial positive controls include exact dyadic pairs, both top sheets,
and certified one-step flow errors below $10^{-12}$ at $2^{-18}$ for
the top and $2^{-21}$ for the orbit. The 256- and 512-step trajectories
cover time 1 and 1/8 respectively for the top and orbit at **both**
resolutions. The tests check the expected fourfold error reduction
under halving and measure the largest absolute invariant drift.
