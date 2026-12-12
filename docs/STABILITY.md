# Tangent stiffness at fixed periods

At stiffness $39/4$ the fully braced F3 cell balances exactly. Stress is
positive on all six internal mechanisms of the two-cell quotient. Still,
three independent directions buckle. The difference comes from allowing
the bars to stretch while the joints move.

## Run and replay

The compiler uses the Python standard library. Run these from the source
root. The last command also needs NumPy 2 for an independent comparison.

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B -c 'import sys; sys.path.insert(0, "."); from verge.f3 import main; main()'
python3 -I -B tests/test_stability.py
python3 -I -B studies/check_stability.py
```

Installed packages expose the same JSON report as `verge-f3`. It includes
the imposed trial, generated integer witnesses, both endpoint certificates
and the coefficients of the critical polynomials in ascending order.

```python
from fractions import Fraction as Q
from verge.lattices import reentrant
from verge.periodic import scan, supercell
from verge.stability import critical_stiffness, witness_energy

cell = reentrant(Q(8, 5), Q(8, 7))
k = Q(6, 13)
result = scan(cell, k)
print(result.supercells[1, 1].verdict)   # CERTIFIED_STABLE
failure = result.supercells[1, 4]
print(failure.verdict)                 # UNSTABLE_BUCKLING
pencil = supercell(cell, (1, 4))
entries = ((i, j, a) for i, row in enumerate(pencil.at(k))
           for j, a in enumerate(row) if a)
print(witness_energy(entries, failure.witness))
print(critical_stiffness(pencil, bracket_only=True))
```

### Model and coordinates

`Cell(points, periods, bars, fixed)` accepts 2D or 3D joint coordinates,
translation vectors and flattened fixed coordinate indices repeated per
cell. Each `Bar(i, j, shift, stress, weight)` goes to a translated copy of
joint $j$. Use integer shifts, signed stress and positive axial weight
(default 1). Coordinates and scalar coefficients must be integers or
fractions. The model uses half squared lengths. For actual bar vector
$d$ and relative displacement $v$, the row of $A$ acts as $d^T v$.
The cell checks $A^T s=0$ at all free coordinates before assembly.
Each bar contributes

$$
v^T(k w d d^T + s I)v = k w (d^T v)^2 + s v^T v.
$$

Here $w$ is the axial weight. This is the full Hessian quadratic form
without a factor of one half. Period vectors stay fixed. An unconstrained
uniform translation in each axis is removed once by fixing that component
on the first joint. Nonidentity characters have no such gauge. Order is
lexicographic cell, joint, axis, skipping fixed components.

`supercell` wraps integer shifts. `quotient` first applies a user-supplied
integer map to the shifts. `bloch` multiplies the target velocity by the
phase raised to the shift and uses the Hermitian norm. Specify phases
in turns with joint order 1, 2, 3, 4 or 6, or give rational unit pairs
$(\cos q,\sin q)$. For nonreal phases write velocities as $x+i\sqrt D y$
with $D=3$ for third and sixth roots, otherwise $D=1$. The metric
$\operatorname{diag}(1,D)$ keeps all entries rational. Witnesses list
$x$ then $y$. Inertias count real dimensions, so a nonreal character
accounts for both conjugate sectors. Real characters count only once.

### Certificates and stiffness search

`certify` takes any rational symmetric matrix. `Pencil(M,G).certify(k)`
uses $kM+G$. The solver reports positive, zero and negative counts in
that order. A negative direction gives `UNSTABLE_BUCKLING`. Otherwise a zero
mode gives `MARGINAL_MECHANISM`, and a positive definite form gives
`CERTIFIED_STABLE`. A scan requires strict positivity in every sector.

Sparse Schur elimination chooses a short nonzero-diagonal pivot row.
Positive row scalings clear denominators and divide out common integer
factors. Each stored row stays proportional to its symmetric Schur row.
If all diagonals vanish, a nonzero off-diagonal gives an invertible
two-coordinate block with one sign of each kind. Back substitution
lifts the first negative direction through the previous positive pivots.
Given both triangles in sparse triplet format, replay costs one pass over
the nonzeros. The example above first extracts them from a dense matrix.

`mechanisms()` restricts $G$ to the kernel of $M=A^T W A$.
For $M\succeq0$, strict positivity of this restriction is necessary
and sufficient for some finite stable stiffness, by taking a Schur
complement on the kernel. `critical_stiffness` rejects an indefinite $M$
or a restriction that fails strict positivity. It returns the infimum for $k\ge0$.
The pair $(0,0)$ covers both stable and marginal origins. Otherwise
doubling and exact bisection isolate the transition. After clearing
denominators, the product of the absolute row sums of $[M\ G]$ bounds
every coefficient of the determinant polynomial. The rational root
theorem therefore bounds a rational root's denominator by that product
$B$. An interval narrower than $1/B^2$ contains at most one such rational.
The solver checks nearest bounded-denominator candidates for exact
singularity. Equal endpoints give the exact threshold. For expensive
algebraic cases `bracket_only=True` allows early exit at width below
$10^{-12}$, even if a large-denominator rational could still be inside.

## The F3 transition

Use the [fully braced geometry and stress convention](https://github.com/aska-physical/fibral-rigidity/pull/11).
Each cell $z$ contains joints $2z\pm(3/5)e_i$. Distinct axes have
intra-cell bars of stress $5/3$ and pore ties of stress 1 between
$(i,s)$ and $(j,r)$ with shift $s e_i-r e_j$. Cross bars of stress
$-2$ join $(i,+)$ to $(i,-)$ one period ahead along $i$.
All axial weights equal one.

For cyclic order $n$ take $z_x+z_y+z_z$ modulo $n$. The layered
four-cell quotient takes $z_x+z_y$ and $z_z$ separately modulo two.
Here the cell count is the index of the translation subgroup.

| Quotient | Positive mechanism directions | Inertia at 39/4 | Critical stiffness (rounded) |
|---|---:|---|---:|
| Primitive | 3 | (15, 0, 0) | 0 |
| Total parity | 6 | (30, 0, 3) | 9.903692495825 |
| Cyclic three | 3 | (51, 0, 0) | 1.304695939014 |
| Cyclic four | 6 | (66, 0, 3) | 9.903692495825 |
| Layered four | 8 | (66, 0, 3) | 9.903692495825 |

Translate the two $x$ joints by $a$ and the others by $b$ along $x$.
Reverse both signs in the second cell. Before omitting the three
translation coordinates, subtract the first joint's velocity everywhere.
The exact energy satisfies

$$
u^T K u /16 = -a^2-2b^2+(8/3+58k/25)(a-b)^2+(8k/25)a^2.
$$

At $k=39/4$ the uniform trial $(1,1)$ gives $48/25$ while $(12,13)$
gives **$-1784/15$**. The alternating phase occurs in both four-cell
quotients. Their extra characters are positive even at $k=0$. The odd
quotient misses the alternating phase. The solver brackets its sextic root
and the alternating quadratic root separately, then checks each bracket
on the full real supercell.

| Index | Lower numerator | Upper numerator | Negative counts below / above |
|---|---:|---:|---:|
| 2 and both 4s | 10889225057077 | 10889225057078 | 3 / 0 |
| 3 | 1434528355657 | 1434528355658 | 4 / 0 |

All endpoints have denominator $2^{40}$. Each upper form has zero nullity.
The [F3 derivation](F3.md) proves the alternating threshold is sharp
over all unit Bloch multipliers for this model and identifies the
three-cell polynomial. This is an analytic argument with executable
finite checks.

## The 500-case study

[Five pin-jointed motifs](../verge/lattices.py) each use 100 distinct
settings. For $0\le i,j<10$ set $h=(30+i)/20$, $c=(j+1)/7$ and
$k=(3+((i+3j)\bmod 10))/13$. The affine Kagome and re-entrant cells
have native mechanisms. A tensioned midpoint pin supplies a transverse
mechanism on each triangulated frame. In the square frame $h/10$ sets
brace tension. Every cell balances and has a nonempty positively stressed
primitive mechanism space.

| Family | Single-cell pass | Of those, fail 2×1 or 2×2 | Pass finite periods | Pass full scan |
|---|---:|---:|---:|---:|
| Kagome | 68 | 0 | 68 | 68 |
| Triangular | 100 | 56 | 44 | 30 |
| Warren | 100 | 17 | 83 | 83 |
| Braced square | 100 | 50 | 50 | 50 |
| Re-entrant | 100 | 8 | 86 | 80 |
| **Total** | **468** | **131** | **331** | **311** |

The baseline misses **131/468** of its releases, or **131/500** of the
study. The default planar grid tests 1×1, 2×1, 1×2, 2×2, 3×1 and 1×4,
plus the eight nonzero phase pairs over $\{0,1/2,1/3\}$ turns and
$(1/3,-1/3)$. An exploratory sweep exposed further long-wave failures.
Two additional probes, $((99+20i)/101,(24+7i)/25)$ and
$(1,(143+24i)/145)$, catch another 20. These probes were selected on
the study cases. The counts describe this adversarial grid only.
Passing explicit `shapes` or `phases` replaces the default grid and
retains the primitive cell.

The [independent comparison](../studies/check_stability.py) builds dense
incidence matrices from the raw joints and bars, keeps translations
through the eigensolve and subtracts their known multiplicity. It checks
the mechanism restriction by SVD and the complex symbols directly.
All **9,000** inertia tuples agreed. The compiler blocked 189 unstable
cases and had **0/500 false-stable releases** against this finite
reference. The floating comparison uses a tolerance of 64 machine
epsilons times matrix order and spectral radius, each floored at one.
Near-zero numerical signs are a limitation of this cross-check.

One serial CPU run on an i9-11900H with Python 3.12.16 and NumPy 2.5.5
took **18.63 ms median** and **26.66 ms p95** per exact scan. The timer
covers matrix assembly, the mechanism restriction and all 17 tangent
checks with witness generation. It excludes case construction (including
balance validation), the numerical oracle and reporting. The script
prints timing separately and uses nearest-rank p95.

For general cells, other periods or incommensurate waves can still fail.
The solver stores dense input forms, and elimination can fill in sparse
rows. Large cells, growing integer coefficients and high-degree
thresholds can make exact reconstruction expensive. Results concern
local quadratic stability at fixed periods. They give no load rating
or guarantee about nonlinear post-buckling dynamics.
