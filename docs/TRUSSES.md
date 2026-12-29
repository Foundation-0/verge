# Supported trusses on the continuous three-torus

Run `python3 -I -B studies/check_torus_3d.py` with NumPy, a C11 compiler
supporting checked 128-bit integers and one BLAS thread. The [study](../studies/check_torus_3d.py)
tests 120 distinct, deliberately adversarial unit cells. Each has one free
joint with three displacement components and fixed pins at $\pm e_i/4$.
The results concern the linearized tangent with fixed periods and repeated
supports. They cover all Bloch phases in $[-\pi,\pi]^3$ for the certified
cells. They make no prediction about yielding or individual member buckling.

| Family | Cells | Strict Gram proofs | Negative modes found¹ | Missed by $2^3$ | Missed by $4^3$ | False stable |
|---|---:|---:|---:|---:|---:|---:|
| Optifab | 30 | 10 | 20 | 20 | 10 | 0 |
| BCC | 30 | 15 | 15 | 15 | 0 | 0 |
| Octet | 30 | 15 | 15 | 15 | 0 | 0 |
| Cubic | 30 | 15 | 15 | 15 | 15 | 0 |
| Total | 120 | 55 | 65 | 65 | 25 | 0 |

¹ Counts are per cell. Every primitive cell passes. The cohort uses a new
stress and anchor sweep, distinct from the 120 inverse-design trials in
[Optifab #33](https://github.com/aska-physical/optifab/pull/33).

## Physical checks and independent labels

A bar of offset $d$, force density $s$ and weight $w$ contributes
$H=wdd^T+sI$. Opposite forces cancel on the free joint. Every Verge member
passes $\|d\|^2-2s/w>0$ for squared rest length and
$\kappa=w\|d\|^2+s>0$ for axial tangent. For a link to a periodic copy,
the contribution is multiplied by $2-2\cos(k\cdot d)$. Each undirected
link is counted once per cell. The BCC links run along all body diagonals,
the octet links along all face diagonals. In cubic indexing these connect
four and two independent sublattices respectively.

Every cell goes through [Gram search](GRAM.md) at margin $1/64$ before
the independent checks. Both Python and the checked native interface replay
each proof. The study assembles the 64 signed quarter-turn blocks directly
from the bars using integer multipliers 0, 2 and 4 after clearing denominators.
It counts inertia over the full grid and both nested grids. The diagonal pin
tangent $P$ gives a separate uniform lower bound
$\min_i P_{ii}+4\sum_{\rm links}\min(0,s)$.
This bound is positive for all 55 certified cells. For each remaining cell
the study requires an exact negative direction, either on the grid or via
a rational unit-circle probe in the raw-bar Bloch assembler. A failed Gram
search alone proves nothing.

## Two ways to miss a mode

[Optifab's pin pairs](ZONE.md#the-cubic-inverse-design-family) have Hookean
axial tangent $a_i/2$ and force density $t/2$ per anchor. The study checks
$\kappa>0$ and the Hookean rest ratio $1-s/\kappa>0$ on the original
members. For the squared-length law it replaces each pair by two unstressed
anchors of tangent $(a_i+2t)/2$ each. This preserves the summed pin tangent
and the code checks equality of every Fourier block. The two constitutive
laws can give different rest lengths and nonlinear responses.

* At $a_i=1$, $t=7/16$ the inertias in positive, zero, negative order are
  $(3,0,0)$, $(24,0,0)$ and $(188,0,4)$ on sides 1, 2 and 4. The real-space
  doubled cell agrees. At $(\pi/2,\pi/2,\pi/2)$ the polarization $(1,-1,0)$
  has eigenvalue $-1/16$ and energy $-1/8$. This motif mixes three face
  links with one body link. Its parity structure differs from pure BCC.
* At $t=1$, $a=(65,65,25)/12+g\mathbf 1$ with $g=1,\ldots,10$ in units
  of $10^{-5}$, all 64 blocks are positive. The equal-phase probes
  $e^{i\theta}=(1-u^2+2iu)/(1+u^2)$ with $u=1+2^{-p}$,
  $3\le p\le9$, find negative energy in every case.

In the cubic family compressed second neighbors in $x,y$ compete with
tensile nearest neighbors. With isotropic pin tangent $A$, the third
polarization has stiffness

$$
 A-2(1-b)^2+(\cos k_x-b)^2+(\cos k_y-b)^2+1-\cos k_z.
$$

For the 15 hidden cases $A=2(1-b)^2-j/1000$ with $j=4,\ldots,8$.
At $k_x=k_y=\arccos b$, $k_z=0$ the stiffness is $-j/1000$. Each
of $b=7/25,3/5,20/29$ admits a rational sine. All 25 off-grid witnesses
have nonintegral rational doubled cosine, which excludes roots of unity.
The cubic cases also fail at finite periods. Restricting the third
polarization to $(k,k,0)$ gives first negative periods 5, 7 and 8
respectively, five cases each. The runner rechecks each period on the
real cyclic quotient with projection $(1,1,0)$.

## Size of the lift

Each tap carries three coordinates. For a dense cubic factorization model,
the work ratio is $N^3/\sum_\nu |\mathcal M_\nu|^3$ relative to all
$N=(m+1)^3$ taps in one matrix. These ratios describe matrix dimensions.
Actual replay also checks every harmonic and depends on integer growth.

| Family | Degree | Taps per block | Cubic work ratio |
|---|---:|---|---:|
| Optifab | 1 | 8 | 1 |
| Octet | 1 | 4, 4 | 4 |
| BCC | 1 | 2, 2, 2, 2 | 16 |
| BCC with all taps | 2 | 9, 6, 6, 6 | 14.29 |
| BCC with pressure pruning | 2 | 9 | 27 |
| Cubic with pressure pruning | 2 | 7 | 57.38 |

The two degree-two BCC rows use the same first stable BCC cell. Unequal
coset sizes explain the smaller reduction before pruning.

## Verification time

On an Intel Core i9-11900H with Python 3.12.16, NumPy 2.5.5 and GCC 16.2.1,
a warm pass over the 55 release certificates took 52.852 ms in Python and
5.156 ms with `verify_gram_c`, a **10.25×** speedup. Each time is the
median of five passes over the full set. The native measurement includes
packing the rational inputs and any exact fallback. All 55 fit the checked
integer path in this run. Compilation and certificate search are outside
the timed passes. Timings go to stderr.
