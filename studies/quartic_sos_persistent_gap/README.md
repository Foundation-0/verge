# A persistent quartic SOS gap

Ahraz Arifuddin

Write $S_2=w^2+x^2+y^2+z^2$ and
$Q_{CL}=w^4+x^2y^2+y^2z^2+z^2x^2-4wxyz$.
For every $0<\varepsilon<1/31$, the form
$Q_\varepsilon=Q_{CL}+\varepsilon S_2^2$ is strictly positive off the
origin and lies outside $\Sigma_{4,4}$.

## Positivity and separation

Replacing the coordinates by their absolute values can only decrease
$Q_{CL}$. On the nonnegative orthant,

$$
Q_{CL}=(w^2-xy)^2+z^2(y-x)^2+2xy(w-z)^2.
$$

Thus $Q_\varepsilon\ge\varepsilon S_2^2$ for every positive
$\varepsilon$. Equality holds at $(1,1,1,1)/2$ on the unit sphere.

Define $L$ by the following moments and their permutations in $x,y,z$.
All remaining quartic moments vanish.

| Monomial | $w^4$ | $x^4$ | $w^2x^2$ | $x^2y^2$ | $wxyz$ |
|---|---:|---:|---:|---:|---:|
| $L$ | 5 | 51 | 10 | 5 | 7 |

The matrix $M_{ij}=L(m_i m_j)$ on the ten quadratic monomials has
ten positive rational $LDL^T$ pivots. Hence $L$ is nonnegative on
sums of squares. Yet $L(Q_\varepsilon)=-8+248\varepsilon$, which
equals $-1/4$ at the certified $\varepsilon=1/32$.

## Degree four on the sphere

For homogeneous components $f_i$ of degree $i$, put

$$
L_{\rm sph}(f)=L(f_4+S_2 f_2+S_2^2 f_0)/248.
$$

This functional sends $1$ to $1$ and annihilates $(1-S_2)h$ for
$\deg h\le2$. For $p=c+\ell+q$ with linear and quadratic parts,
$248L_{\rm sph}(p^2)=L((q+cS_2)^2)+\sum_{u=w,x,y,z}L((u\ell)^2)$.
The lifted matrix has rank 14 with kernel spanned by $1-S_2$.
Applying the functional to any degree-four SOS lower certificate gives

$$
\gamma\le L_{\rm sph}(Q_{CL})=-1/31<0=\min_{S^3}Q_{CL}.
$$

## Comparisons

The ternary restrictions $z=0$, $w=x$, and $z=y$ equal respectively
$w^4+(xy)^2$, $(x^2-yz)^2+x^2(y-z)^2$, and
$(w^2-y^2)^2+2y^2(w-x)^2$.

The Reznick multiplier succeeds at degree six. Set
$(a,b,c)=(xw^2,xy^2,xz^2)-(wyz,wyz,wyz)$ and
$B=a^2+b^2+c^2+(a-b)^2+(a-c)^2+(b+c)^2$. Then

$$
3S_2Q_{CL}=3(w^3-xyz)^2+\sum_{\rm cyc(x,y,z)} B.
$$

Three copies of $(f/3)^2$ represent $f^2/3$ over the rationals.

For $R=x^2+y^2+z^2$, the identity
$36(1+xyz)+(R-3)(2R+12)=\sum_{\rm cyc}(6(x+yz)^2+(x^2-y^2)^2)$
is sharp at $(-1,1,1)$. Rescaling gives the exact degree-four
Lasserre minimum $-1/(3\sqrt{3})$ on $S^2$.

## Verification

The five Pure-Init Lean 4.36.0 modules prove 91 theorems over integers
with empty axiom lists, including the cleared separation, sphere bound
and sextic identity. The real inequalities above follow from the
polynomial identities and positive rational pivots.

Running `verify.py` regenerates `QUARTIC_SOS_GAP_CERT.json` using
integer and rational arithmetic. Sorted words encode monomials, with
the empty word denoting one. The negative controls raise $L(wxyz)$
to 8 and reverse the sign of $w^4$ separately. The first yields a
negative pivot and the second gives $-1$ at $(1,0,0,0)$.
