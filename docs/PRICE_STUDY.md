# Guided prestress and cable study

Run [the study](../studies/check_extremal_prices.py) from the checkout root
with NumPy and SciPy installed. [Solver and certificate format](PRICES.md)
covers the exact APIs.

```sh
python3 -I -B studies/check_extremal_prices.py
```

Each exponent gives twelve LPs and eight LCPs, half feasible in each family.
The inputs use integers and fractions until the call to SciPy. The extreme
stiffness ratios stress the arithmetic. They are synthetic and carry no
claim about the attainable modulus of a material or a safe working load.

## Prestress by actuator stroke

Two stiff axial rods representing a carbon-fiber reinforced polymer link
three pins sliding along the x axis. Each pin has a compliant diagonal
hold to a fixed anchor one unit to the left and one unit below. With
$k=2^T$, the axial weights are 1 and $1/k$ respectively. The study uses
`Cell` and `supercell` at zero initial stress to assemble the tangent

$$
K=\begin{pmatrix}
1+1/k & -1 & 0 \\
-1 & 2+1/k & -1 \\
0 & -1 & 1+1/k
\end{pmatrix}.
$$

The uniform mode has stiffness $1/k$ and the stiffest mode $3+1/k$.
Three individual actuators and one linked actuator with positive ratios
$p$ impose increments $[I\ p]x$ with $x\ge0$. The LP minimizes stroke cost
$c^Tx$ for the requested preload $K[I\ p]x=b$. The linked stroke costs
less than its separate components. This gives a genuine choice of support
and a nonzero objective.

We prescribe $b=Ku$ and withhold $u$ from the solver. Since $K$ is positive
definite, feasibility is equivalent to $u\ge0$. Six targets are positive,
three with a common offset proportional to $k$ that keeps the hold force
finite as the holds soften. Six targets reverse one pin. These are
linearized, dimensionless stroke units. The large uniform offsets test
cancellation in the tangent model, with no large-displacement prediction.

## Tension-only segments

Four cables connect two fixed ends through three sliding pins. The
supports have stiffness $(1,k,1)$. The extension map takes pin motion
$(a,b,c)$ to $B(a,b,c)^T=(a,b-a,c-b,-c)^T$. Eliminating the pin motion
under cable tensions $z$ gives remaining slack

$$
w=Mz+q,\qquad M=B\operatorname{diag}(1,1/k,1)B^T+\operatorname{diag}(d).
$$

Here $q$ is signed slack before tensioning and $d\ge0$ is segment
compliance. The two elastic and two inextensible feasible cases use
$q=w-Mz$ from complementary pairs with different taut segments. In four
inextensible cases the total cable length falls short. The all-ones
vector annihilates $M$ and has negative pairing with $q$, so nonnegative
slack is impossible.

For this family all off-diagonal entries of $M$ are nonpositive.
HiGHS minimizes $\sum_i z_i$ subject to $z,w\ge0$. If both $z_i$ and
$w_i$ were positive, slightly decreasing $z_i$ would lower the objective
without reducing any other slack. This makes the linear comparison valid
for these cables. A general monotone LCP need not have this property.

## Measurements

The exact paths replay each certificate in the original units with both
the rational and native verifiers. The unscaled comparator uses the same
two-phase simplex and lexicographic Lemke fallback without price hints or
scaling. SciPy calls `linprog(method="highs")` with default tolerances.
An optimal status counts as feasible. An infeasible status counts as
infeasible. The table separates any unbounded or failed call. Positive
objectives on nonnegative variables exclude unbounded minima here.

| T | Family | Prices verified | Unscaled verified | HiGHS correct | False feasible | False infeasible | Other | HiGHS exact |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|
| 10 | LP | 12 | 12 | 12 | 0 | 0 | 0 | 0 |
| 10 | LCP | 8 | 8 | 8 | 0 | 0 | 0 | 4 |
| 30 | LP | 12 | 12 | 10 | 0 | 1 | 1 | 0 |
| 30 | LCP | 8 | 8 | 6 | 0 | 2 | 0 | 2 |
| 60 | LP | 12 | 12 | 3 | 6 | 3 | 0 | 0 |
| 60 | LCP | 8 | 8 | 2 | 4 | 2 | 0 | 2 |
| 100 | LP | 12 | 12 | 3 | 6 | 3 | 0 | 0 |
| 100 | LCP | 8 | 8 | 2 | 4 | 2 | 0 | 2 |
| 150 | LP | 12 | 12 | 3 | 6 | 3 | 0 | 0 |
| 150 | LCP | 8 | 8 | 2 | 4 | 2 | 0 | 2 |

The final column counts solutions whose binary values replay exactly
against the original equations. For an LP this includes the equality
marginals as dual prices. For an LCP slack is recovered exactly from the
reported tension. SciPy does not return a Farkas certificate here.
An inexact float solution can still give the correct feasibility verdict.

Above $2^{53}$, HiGHS accepted 30/30 infeasible requests and rejected
15/30 feasible ones. At these scales $1+1/k$ rounds to 1 in binary64,
removing the LP's grounding stiffness. Shortfalls can also vanish during
input conversion. Smaller scales can still encounter solver tolerances.
The extra LP result at $T=30$ was an unbounded status. These rates depend
on the chosen units, cases and SciPy version.

Median wall time per call in milliseconds follows. The timer includes
conversion to FP64 for HiGHS and internal certificate checks for the
exact solvers. It excludes one-time compilation, model assembly, and
the separate independent replays. The run used Python 3.12.16, SciPy
1.18.1 and an Intel Core i9-11900H.

| T | LP prices | LP unscaled | LP HiGHS | LCP prices | LCP unscaled | LCP HiGHS |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 0.566 | 0.208 | 0.864 | 0.603 | 0.258 | 0.829 |
| 30 | 0.673 | 0.290 | 0.840 | 0.656 | 0.300 | 0.766 |
| 60 | 0.693 | 0.249 | 0.901 | 0.663 | 0.306 | 0.908 |
| 100 | 0.746 | 0.258 | 0.918 | 0.661 | 0.306 | 0.902 |
| 150 | 0.771 | 0.269 | 0.918 | 0.659 | 0.309 | 0.901 |

The unscaled exact pivots were fastest on these small systems. At $T=10$
the price pass added about 0.36 ms per LP and 0.35 ms per LCP over the
plain exact solver. Both still finished within the time of a SciPy call
on this machine. The sample sizes are small and timings include interface
overhead.
