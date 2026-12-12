# Integer conservation certificates

`certificates.emit(directory, field)` generates `GeneratedCert.lean` and standalone
`replay.c` in an existing directory. The field is a constant 4×4 generator
with exact integer or `Fraction` entries and $F^T\eta+\eta F=0$ for
$\eta=\operatorname{diag}(-1,1,1,1)$. Each invocation emits 19 identities.
The two suites of seven mechanical identities cover v1's nominal and alternate
coefficients. The final five use the supplied field.
`emit_laws(directory, laws)` accepts a smaller suite, including
`top("", inertia)` or `spring("", a, b)` with fitted rational coefficients.

| System | Nominal | Alternate | Identities |
| --- | --- | --- | --- |
| Top | (1, 2, 4) | (1, 3/2, 7/2) | Energy and squared norm |
| Orbit | (2, 1) | (3/2, 7/4) | Energy and three angular momenta |
| Joint | (3, 1), gain 4 | (2, 3/2), gain 3 | Energy change plus dissipation |
| Lorentz force | Input field | | Shell and four components of `u − F x` |

## The witness

For indeterminate old state, new state and step `h`, Python multiplies out the
right side and checks every coefficient of the formal identity

$$
L = \sum_i w_i r_i \quad\text{in }\mathbb Q[\text{old},\text{new},h].
$$

Each $r_i$ is a step residual. The left side $L$ is an invariant change,
twice the change for angular momenta, or the joint change plus
$hd(P+p)^2/2$. The last term is nonnegative for $h\ge 0$.
For EM, use $r_x=X-x-h(U+u)/2$ and
$r_u=U-u-hF(U+u)/2$. The mass-shell witness is
$(U+u)^T\eta r_u$, because $v^T\eta F v=0$.
The translation charges have witness $r_u-F r_x$.
These identities imply the invariants whenever the step residuals vanish.
The root selection, input cone and numerical accuracy checks are separate.

Write $d(p)$ for the least common multiple of the coefficient denominators
of $p$. Set $D=\operatorname{lcm}(d(L),\{d(w_i)d(r_i)\}_i)$.
Choose $a_i=d(w_i)$ and the unique positive integer $b_i$
with $a_i b_i=D$. The emitted equality is

$$
[DL] = \sum_i [a_i w_i] [b_i r_i].
$$

Brackets indicate integer polynomials. Python requires all scaled coefficients
to be integral, bounded by $2^{56}$ in magnitude and recoverable exactly by
reintroducing their denominators. It checks every scale in $[1,2^{56}]$.
On the v1 counterexample, scaling 3/2, 7/2 and 7/4 by 4 gives 6, 14 and 7.
The old integer interpretation gave 1, 3 and 1 before scaling. A complete
identity may require a larger scale for its products, such as 16 for the
alternate top energy.

## Independent replay and limits

* The C program verifies each positive scale and product of scales. It performs
  a fresh sparse polynomial convolution with GCC `__int128` arithmetic.
  It stores signed 64-bit inputs, widens before multiplication and checks
  addition for overflow. Each variable occupies a three-bit exponent, ordered
  by the variable list in the C initializer. The product degree bound of five
  ensures that key addition cannot carry between variables. It rejects more
  than 17 variables, 64 terms per factor, 6 products or 512 accumulated keys.
  Every coefficient in the resulting difference must vanish. Four negative
  controls per identity alter a law coefficient, a residual coefficient,
  a zero scale and a negative scale.
* The Lean text states positivity of $D$ and the integer polynomial identity.
  The intended tactics are core `decide` and `grobner`. Lean was never run.
  The source is unchecked by Lean and carries no kernel verification claim.
* `python3 -I -B test_certificates.py` reads back both text formats and
  compares them to the rational originals. It checks the all-zero field,
  compiles a dense field with six signed fractional parameters, reproduces
  the floor counterexample and rejects a rational coefficient change of
  $2^{-54}$. The build and replay require only Python's standard library and GCC.
