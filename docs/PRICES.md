# Exact prices for prestress and tension-only constraints

[`verge.extremal_prices`](../verge/extremal_prices.py) accepts integers and
`fractions.Fraction` entries. Each dimension must be in 1 through 512.
The scaled solver builds [the C11 market](../verge/prices.c) in a temporary
directory once per process. Use a compiler supporting `__int128`.
The unscaled solvers and default verifiers use only the Python standard library.

```python
from fractions import Fraction as Q
from verge.extremal_prices import solve_lp, verify_lp, solve_lcp, verify_lcp

soft = Q(1, 1 << 150)
A = ((1, 1), (1, 1 + soft))
b, c = (2, 2 + soft), (2, 1)
lp = solve_lp(A, b, c)
print(lp.x, verify_lp(A, b, c, lp))  # (1, 1), True

M = ((1, -1), (-1, 1))
q = (1 - soft, -1)
lcp = solve_lcp(M, q)
print(lcp.u, verify_lcp(M, q, lcp, native=True))  # a separator, True
```

## Certificate contracts

Each result contains only the indicated vectors. Unused fields are empty
tuples. Replay uses the input in its original units.

| Result | Checks |
|---|---|
| `LP(x, y)` | $Ax=b$, $x\ge0$, $A^T y\le c$, $c^T x=b^T y$ |
| `LP(u=...)` | $A^T u\le0$, $b^T u>0$ |
| `LP(x=..., ray=...)` | $x$ feasible, $d=\text{ray}\ge0$, $Ad=0$, $c^T d<0$ |
| `LCP(z, w)` | $w=Mz+q$, $w,z\ge0$, $z_i w_i=0$ for every pair |
| `LCP(u=...)` | $u\ge0$, $M^T u\le0$, $q^T u<0$ |

Both LCP entry points check $M+M^T\succeq0$ by exact inertia, so skew
couplings and singular modes are allowed. In a cable system $z_i$ is
tension and $w_i$ is slack. An infeasibility witness rules out even a
nonnegative pair satisfying the affine equations.

Every solve checks its result with rational arithmetic. Passing
`native=True` to either verifier clears denominators separately in
each dot-product operand and checks the sign by C11 convolution of
signed base-$2^{30}$ digits. Each coefficient has at most $1024\cdot64$
products of 30-bit digits plus a carry. A signed 128-bit accumulator
covers this bound. Operands wider than 1,920 bits after clearing use
Python fractions. Input validation, comparisons and inertia stay in Python.
The [physical study](PRICE_STUDY.md) runs both replay paths.

## Scaling and support selection

The market adapts the extremal prices and quadratic sections of OpenAI's
*Strongly Polynomial Linear Programming* (November 24, 2026). It uses a
finite pool of singleton bids and a local sign probe. A price is a search
hint. The engineering solver has no strongly polynomial complexity guarantee.

1. Balance LP column magnitudes, then rows with their loads, then columns
   again. Use integer bit lengths to choose all dyadic factors. For an LCP,
   apply up to six diagonal congruences that approximately divide each
   row and corresponding column by the square root of its row maximum.
2. On these scaled data set $H=A^T A$ and $r=A^T b-c$ for an LP, or
   $H=M$ and $r=-q$ for an LCP. Normalize the objective or the LCP load
   by a common positive power of two. Given prices $p$, probe the signs
   of $r_i-\sum_{j\ne i}H_{ij}2^{p_j-4}$, using the negative label at zero.
   This is a Jacobi estimate of which coordinates should be positive.
   The probes use cleared integer rows.
3. For each coordinate give each sign $h=\pm1$ four experts with bids
   $a=1,2,3,4$. An expert's utility is $\max(0,a-hp_i)$. The weighted
   sum of these hinges separates by coordinate. The C kernel finds its
   minimum by accumulating slope changes in breakpoint order. On a flat
   interval it takes the minimizer nearest zero.
4. With probe label $v_i$, pay $g=h v_i$ on a winning bid and zero for
   the outside option. Pay the smaller amount on ties. The kernel checks
   that $\sum_e w_e g_e\le0$ and updates wealth by $1+g/2$ using integers
   in units of $2^{-k}$ after round $k$. Starting from unit wealth, use
   the smallest odd $k$ with $(3/2)^k>(8n)^2$. The coordinatewise medians
   set the final powers of two and the predicted support.

For the LP the resulting problem is $(RAD,Rb,hDc)$ with positive diagonal
$R,D$ and cost factor $h>0$. Recover $x=Dx'$ and $y=Ry'/h$. Try a basis
in descending price order, then use two-phase simplex with Bland's rule
in that same order. Artificial columns track dual row operations even for
redundant equalities. A failed phase one supplies the separator $Ru'$.

For the LCP solve $(DMD,hDq)$, recovering $z=Dz'/h$ and $w=D^{-1}w'/h$.
First try making $w_i$ zero at positive median prices and $z_i$ zero
elsewhere. If the principal solve fails, Lemke pivots with a unit covering
column and lexicographically perturbed right-hand side. The identity
columns track the perturbation exactly. A secondary ray with positive
artificial value supplies the separating direction in $z$, mapped back by
$D$. A zero artificial value already gives a complementary pair.

Both solvers accept `scaled=False` to run the plain pivots with the same
certificate contracts. On small models they can be faster because they
skip market and equilibration costs.
