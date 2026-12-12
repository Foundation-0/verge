# Discovery gate

`discovery.identify(rows, sigma)` expects 16k+1 ordered samples, k ≥ 16, at 50 Hz.
Each coordinate is an integer in units of 10⁻¹⁰ with magnitude at most 16 in
physical units. Use three angular-momentum components for the Euler top or
six components (q, p) for a central quartic force. A fixed unknown proper
rotation is allowed. Supply the per-coordinate standard deviation σ in
physical units. The API rounds σ up to the next tick and returns a tuple
of rational coefficients only on `ACCEPT`.

## Exact checks

Each panel spans eight intervals. Closed Newton–Cotes quadrature integrates
the force basis on the observed states. Exact normal equations on the first
half of the panels fit the five free entries of a symmetric matrix A modulo
identity for L′ = L × A L, or a and b for p′ = −(a + 2b q²)q. A singular
fit abstains. For the top, integer positive-definiteness tests on tI ± A
isolate the extreme eigenvalues to one tick. The trace encloses the middle
one. Set the least principal coefficient to 1. The eigenvector sensitivity
factor used here is the spectral diameter divided by the smallest adjacent
gap. We abstain when its certified upper bound exceeds 48 or the lower gap
bound is nonpositive. This cutoff is a conditioning policy.

The rational search radius is ρ = 8σ + 10⁻⁷ with denominator limit D = 24
for the top and 12 for the orbit. Two distinct reduced rationals in this
set differ by at least 1/(D(D−1)) by cross multiplication. The gate requires
2ρ below that separation and checks the candidate distance, including
three ticks of spectral enclosure for the top. Thus σ = 10⁻² rules out
every snap before fitting. This proves uniqueness **within the radius**.
The choice of radius for these O(1) signals is empirical.

Every accepted trace satisfies a componentwise panel residual bound of
10σ + 10⁻⁷ on **both** halves, including q′ = p on the orbit. For the top,
the fitted eigenbasis admits an inertia tensor with the selected principal
coefficients and a scalar identity shift. Its difference from the fit has
operator norm at most the enclosed coefficient discrepancy δ. The bound
adds δ max |L|² times the sum of absolute quadrature weights to the
fitted residual, using |L × ΔA L| ≤ δ |L|². We also bound the range of
|L|² by 30σ times the maximum norm rounded up to ticks plus 10⁻⁷. These
are exact tests of sampled equations. A continuous solution between samples
and the physical origin of the measurements remain assumptions.

## Statistical checks on the orbit

Let r = q·q, u = p·p, s = q·p and v = σ². Independent centered Gaussian
coordinate errors give unbiased estimates r−3v, u−3v and r²−10vr+15v²
of the corresponding noise-free quantities before sensor quantization.
Use these in two linear contrasts.

* Sum the corrected energy E = u + ar + br² in eight equal disjoint
  windows, excluding the last endpoint. Weight their sums by −7, −5,
  −3, −1, 1, 3, 5, 7. Viscous drag gives E′ = −2γu. Its response scale
  uses the same contrast of the cumulative left sums of 2u Δt.
* For a sextic potential term εr³, the quartic energy error oscillates.
  Use the integral of w(u − ar − 2br²) + w′ s with w = t(T−t). Integrating
  by parts gives 3ε ∫ w r³ dt in the undamped model. We use the measured
  r³ as a plug-in response and endpoint-corrected trapezoidal quadrature
  with seven correction weights per side.

For each contrast T, approximate Var(T) by v times the sum of its squared
per-sample gradient norms at the observations. Include a numerical allowance
of 10⁻⁸ times the sum of absolute observation weights in quadrature.
T² > 25 Var(T) trips `FAULT_NONCONSERVATIVE` for the **candidate law**.
A sextic system can itself conserve energy. A nonpositive response R or
(|T| + 5√Var(T))/R above 10⁻⁷ for drag or 10⁻⁵ for the sextic term causes
`ABSTAIN_LOW_SNR`. All comparisons use exact integer squares. The reported
5√Var(T)/R is a nominal response floor. The variance model is first order,
conditional on the candidate. Correlation, selection, repeated looks and
other forces can change its operating characteristics.

## Reproduction

`python3 -I -B test_discovery.py` runs a deterministic order-ten modified
midpoint extrapolation simulator with floating-point readout, then rounds
the rotated noisy states to integer ticks. The four systems are nominal
and fractional tops and orbits. The 1,601-sample sweep uses seeds
7000 + 31k for k = 0…7. All 32 recover at σ = 0 and 10⁻⁶. At 10⁻⁴ the
16 tops recover and all 16 orbits abstain. At 10⁻³ and 10⁻² every trace
abstains, and none passes with σ underreported as 10⁻⁴. With seed 12345
and σ = 10⁻⁵, the conditioning bounds for gaps 1/4, 1/8, 1/12, 1/24 are
about 12, 24, 36, 72. Only the last abstains.

The stealth grid uses (a,b) = (2,1), seed 12345 and σ = 10⁻⁴. An abstention
at 1,601 samples triggers a second test on 32,001 samples including that
prefix. The unperturbed control abstains first, then recovers (2,1).

| Quantity | Short 5σ floor | Extended 5σ floor | First fault on grid | Undetected on grid |
| --- | --- | --- | --- | --- |
| γ | 1.50×10⁻⁶ | 1.69×10⁻⁸ | 10⁻⁷ | 10⁻⁸ |
| ε | 3.60×10⁻⁵ | 8.04×10⁻⁶ | 10⁻⁵ | 10⁻⁶ |

The smallest requested perturbations scored 29.89 and 5.38 standard errors
on extension. Both smaller probes were accepted as quartic motion. These
observations describe one seed, one trajectory and a finite grid. They give
no universal detection threshold or guarantee of exact conservativity.
