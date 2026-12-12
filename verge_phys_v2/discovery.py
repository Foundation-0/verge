"""Conservative-law identification from 50 Hz observations in 10^-10 ticks.

The gate consumes integers, uses exact arithmetic and never exports a candidate
on a fault or abstention. Statistical scope and thresholds are in discovery.md.
"""
from fractions import Fraction as Q
from math import ceil, isqrt, lcm
from typing import NamedTuple

S = 10**10
HZ = 50
OK = "ACCEPT"
LOW = "ABSTAIN_LOW_SNR"
FAULT = "FAULT_NONCONSERVATIVE"
_W = (989, 5888, -928, 10496, -4540, 10496, -928, 5888, 989)
_SCALE = HZ * 14175  # integral of ordinary rate uses weights 4*_W/_SCALE
_Z = 5
_EDGE = (36799, 176648, 54851, 177984, 89437, 130936, 119585, 120960)


class Verdict(NamedTuple):
    status: str
    coefficients: tuple
    metrics: dict


def _solve(rows):
    """Integer normal equations, followed by exact pivoted elimination."""
    n = len(rows[0]) - 1
    m = [[Q(sum(row[i] * row[j] for row in rows)) for j in range(n + 1)]
         for i in range(n)]
    for j in range(n):
        k = max(range(j, n), key=lambda i: abs(m[i][j]))
        m[j], m[k] = m[k], m[j]
        if not m[j][j]:
            return None
        m[j] = [x / m[j][j] for x in m[j]]
        for i in range(n):
            if i != j:
                m[i] = [x - m[i][j] * y for x, y in zip(m[i], m[j])]
    return tuple(row[n] for row in m)


def _panels(xs, top):
    """Integrated equations in observation axes. Last entry is the response."""
    for i in range(0, len(xs) - 1, 8):
        panel = xs[i:i + 9]
        if top:
            xx = yy = zz = xy = xz = yz = 0
            for w, (x, y, z) in zip(_W, panel):
                xx += w * x * x
                yy += w * y * y
                zz += w * z * z
                xy += w * x * y
                xz += w * x * z
                yz += w * y * z
            # Five coefficients of symmetric A mod identity. Azz = 0.
            dx, dy, dz = (_SCALE * S * (b - a) for a, b in zip(panel[0], panel[-1]))
            yield (0, -4*yz, -4*xz, 4*xy, 4*(yy-zz), dx)
            yield (4*xz, 0, 4*yz, 4*(zz-xx), -4*xy, dy)
            yield (-4*xy, 4*xy, 4*(xx-yy), -4*yz, 4*xz, dz)
        else:
            wr = [w * (x*x+y*y+z*z) for w, (x, y, z, *_) in zip(_W, panel)]
            for j in range(3):
                q = sum(w * row[j] for w, row in zip(_W, panel))
                rq = sum(w * row[j] for w, row in zip(wr, panel))
                dp = panel[-1][j+3] - panel[0][j+3]
                yield (-4*q*S*S, -8*rq, _SCALE * S*S * dp)


def _integer(coeff):
    d = lcm(*(q.denominator for q in coeff))
    return d, tuple(int(q*d) for q in coeff)


def _spectrum(fit):
    """Enclose eigenvalues of A on a 1/S grid via Sylvester's criterion."""
    d, (a, b, xy, xz, yz) = _integer([x*S for x in fit])

    def upper(sign):
        lo, hi = -100*S, 100*S
        while hi - lo > 1:
            mid = (lo + hi) >> 1
            x, y, z = mid*d - sign*a, mid*d - sign*b, mid*d
            minor = x*y - xy*xy
            det = minor*z - x*yz*yz - y*xz*xz - sign*2*xy*xz*yz
            if x > 0 and minor > 0 and det > 0:
                hi = mid
            else:
                lo = mid
        return hi

    low, high = -upper(-1), upper(1)
    middle = Q(a+b, d) - low - high
    # low and high are outer bounds with width <= 1 tick each.
    gap = min(middle-low, high-middle) - 3
    kappa = Q(high-low, gap) if gap > 0 else None
    return (Q(1), 1+Q(middle-low, S), 1+Q(high-low, S)), kappa


def _residual(rows, coeff, units):
    d, c = _integer(coeff)
    worst = max(abs(sum(x*y for x, y in zip(row, c)) - row[-1]*d)
                for row in rows)
    return Q(worst, d * _SCALE * units * S)


def _position_error(xs):
    worst = 0
    for i in range(0, len(xs)-1, 8):
        panel = xs[i:i+9]
        for j in range(3):
            dq = panel[-1][j] - panel[0][j]
            integral = 4 * sum(w * row[j+3] for w, row in zip(_W, panel))
            worst = max(worst, abs(_SCALE*dq - integral))
    return Q(worst, _SCALE * S)


def _central(xs, coeff, ticks, metrics):
    """Exact integer drift statistics, including a virial test for shape error."""
    d, (a, b) = _integer(coeff)
    ss, v = S*S, ticks*ticks
    n = len(xs) - 1
    h = n >> 3
    energy = [0]*8
    energy_var = [0]*8
    exposure = [0]*8
    accumulated = virial = virial_var = leverage = mass = 0
    for i, (x, y, z, px, py, pz) in enumerate(xs):
        r = x*x + y*y + z*z
        u = px*px + py*py + pz*pz
        s = x*px + y*py + z*pz
        # Unbiased under independent Gaussian readout noise in three axes.
        r2 = r*r - 10*v*r + 15*v*v
        kinetic = d*ss*(u-3*v)
        if i < n:
            j = i // h
            energy[j] += kinetic + a*ss*(r-3*v) + b*r2
            energy_var[j] += 4*((d*ss)**2*u + (a*ss + 2*b*r)**2*r)
            exposure[j] += accumulated
            accumulated += 2*kinetic

        # Weak form of s' = u - ar - 2br^2. w vanishes at both ends.
        factor = _EDGE[min(7, i, n-i)]
        w = factor*i*(n-i)
        dw = factor*HZ*(n-2*i)
        virial += w*(kinetic - a*ss*(r-3*v) - 2*b*r2) + dw*d*ss*s
        k = a*ss + 4*b*r
        virial_var += (4*w*w*((d*ss)**2*u + k*k*r) + (dw*d*ss)**2*(r+u)
                       + 4*w*dw*d*ss*s*(d*ss-k))
        leverage += 3*w*d*r**3
        mass += w

    weights = (-7, -5, -3, -1, 1, 3, 5, 7)
    drift = sum(w*e for w, e in zip(weights, energy))
    response = sum(w*e for w, e in zip(weights, exposure))
    # Fixed RMS allowances for quadrature and synthetic integration errors.
    floor = d * 10**32  # 10^-8 in units of d * S^4
    vd = v*sum(w*w*g for w, g in zip(weights, energy_var)) + (floor*32*h)**2
    vv = v*virial_var + (floor*mass)**2
    metrics.update(secular_z2=Q(drift*drift, vd), virial_z2=Q(virial*virial, vv))
    if drift*drift > _Z*_Z*vd:
        return FAULT, "secular"
    if virial*virial > _Z*_Z*vv:
        return FAULT, "virial"
    # Five-sigma response floors, squared. A short trace can be inconclusive.
    if response <= 0 or leverage <= 0:
        return LOW, "excitation"
    metrics.update(gamma_floor2=Q(_Z*_Z*vd*HZ**2, response**2),
                   sextic_floor2=Q(_Z*_Z*vv*ss**2, leverage**2))
    gamma_margin = response - 10**7 * HZ * abs(drift)
    eps_margin = leverage - 10**5 * ss * abs(virial)
    if gamma_margin <= 0 or gamma_margin**2 < vd*(_Z*HZ*10**7)**2:
        return LOW, "damping resolution"
    if eps_margin <= 0 or eps_margin**2 < vv*(_Z*ss*10**5)**2:
        return LOW, "sextic resolution"
    return OK, "resolved"


def identify(samples, sigma):
    """Input integer rows (Lx,Ly,Lz) or (qx,qy,qz,px,py,pz), sigma in physical units."""
    metrics = {}

    def reject(status, reason):
        return Verdict(status, (), dict(metrics, reason=reason))

    if len(samples) < 257 or (len(samples)-1) % 16 or len(samples[0]) not in (3, 6):
        raise ValueError("expected 16k+1 rows, k >= 16")
    dim = len(samples[0])
    if any(len(row) != dim or any(type(x) is not int or abs(x) > 16*S for x in row)
           for row in samples):
        raise ValueError("invalid integer ticks")
    sigma = Q(str(sigma))
    if sigma < 0:
        raise ValueError("negative sigma")
    top = dim == 3
    limit = 24 if top else 12
    ticks = ceil(sigma*S)
    radius = Q(8*ticks+1000, S)
    if 2*radius*limit*(limit-1) >= 1:
        return reject(LOW, "rational resolution")
    rows = list(_panels(samples, top))
    fit = _solve(rows[:len(rows) >> 1])
    if not fit or max(map(abs, fit)) > 16:
        return reject(LOW, "excitation")
    raw = fit
    if top:
        raw, kappa = _spectrum(fit)
        metrics["gap_kappa_upper"] = kappa
        if kappa is None or kappa > 48:
            return reject(LOW, "spectral conditioning")
    coeff = tuple(x.limit_denominator(limit) for x in raw)
    if min(coeff) <= 0 or max(coeff) > 16:
        return reject(LOW, "domain")
    discrepancy = max(abs(x-y) for x, y in zip(raw, coeff))
    metrics["coefficient_error"] = discrepancy
    bound = Q(10*ticks+1000, S)
    if top:
        error = _residual(rows, fit, S)
        norms = [sum(t*t for t in row) for row in samples]
        if max(norms)-min(norms) > 30*ticks*ceil_sqrt(max(norms)) + 1000*S:
            return reject(FAULT, "Casimir")
    else:
        error = max(_residual(rows, coeff, S*S), _position_error(samples))
        status, reason = _central(samples, coeff, ticks, metrics)
        if status != OK:
            return reject(status, reason)
    delta = discrepancy + (Q(3, S) if top else 0)
    if delta > radius:
        return reject(LOW, "rational mismatch")
    if top:
        # Use the fitted eigenbasis. The spectral norm of the change, modulo
        # a scalar identity, is <= delta. Each rate changes by <= delta*|L|².
        error += delta * Q(4*sum(map(abs, _W))*max(norms), _SCALE*S*S)
    metrics["panel_error_upper"] = error
    if error > bound:
        return reject(FAULT, "integrated dynamics")
    return Verdict(OK, coeff, metrics)


def ceil_sqrt(n):
    m = isqrt(n)
    return m + int(m*m != n)
