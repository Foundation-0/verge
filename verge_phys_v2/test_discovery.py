"""Synthetic independent continuous-time fixtures for the discovery gate."""
import json
import math
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discovery import FAULT, HZ, LOW, OK, Q, S, identify


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def _rotation(rng):
    q = [rng.gauss() for _ in range(4)]
    n = math.hypot(*q)
    w, x, y, z = (v/n for v in q)
    return ((1-2*y*y-2*z*z, 2*x*y-2*w*z, 2*x*z+2*w*y),
            (2*x*y+2*w*z, 1-2*x*x-2*z*z, 2*y*z-2*w*x),
            (2*x*z-2*w*y, 2*y*z+2*w*x, 1-2*x*x-2*y*y))


def _measure(states, sigma, seed):
    rng = random.Random(seed)
    axes = _rotation(rng)
    read = rng.gauss
    sigma = float(sigma)
    rows = []
    for state in states:
        if len(state) == 3:
            x, y, z = state
            rows.append(tuple(round(S*(x*u+y*v+z*w+read(0, sigma))) for u, v, w in axes))
        else:
            x, y, px, py = state
            rows.append(tuple(round(S*(x*u+y*v+read(0, sigma))) for u, v, _ in axes)
                        + tuple(round(S*(px*u+py*v+read(0, sigma))) for u, v, _ in axes))
    return rows


def _gragg():
    # Lagrange evaluation at h^2 = 0, smoothed modified-midpoint extrapolation.
    ns = range(2, 11, 2)
    for n in ns:
        weight = math.prod(Q(n*n, n*n-m*m) for m in ns if m != n)
        yield n, 1/(HZ*n), float(weight)/2


_GRID = tuple(_gragg())


def top(coef=(1, 2, 4), n=1600):
    a, b, c = map(float, coef)
    u, v, w = c-b, a-c, b-a
    x, y, z = 0.8, 0.65, 0.75
    yield x, y, z
    for _ in range(n):
        xx = yy = zz = 0.
        for count, h, weight in _GRID:
            l, m, r = x, y, z
            i, j, k = x+h*u*y*z, y+h*v*x*z, z+h*w*x*y
            for _ in range(count-1):
                l, m, r, i, j, k = i, j, k, l+2*h*u*j*k, m+2*h*v*i*k, r+2*h*w*i*j
            xx += weight*(l+i+h*u*j*k)
            yy += weight*(m+j+h*v*i*k)
            zz += weight*(r+k+h*w*i*j)
        x, y, z = xx, yy, zz
        yield x, y, z


def orbit(coef=(2, 1), n=1600, gamma=0., eps=0.):
    a, b = map(float, coef)
    x, y, p, q = 1.35, 0., 0.2, 1.05
    yield x, y, p, q
    for _ in range(n):
        xx = yy = pp = qq = 0.
        r = x*x+y*y
        k0 = a+(2*b+3*eps*r)*r
        for count, h, weight in _GRID:
            l, m, u, v = x, y, p, q
            i, j = x+h*p, y+h*q
            f, g = p-h*(k0*x+gamma*p), q-h*(k0*y+gamma*q)
            d = 2*h
            for _ in range(count-1):
                r = i*i+j*j
                k = a+(2*b+3*eps*r)*r
                ii, jj = l+d*f, m+d*g
                ff, gg = u-d*(k*i+gamma*f), v-d*(k*j+gamma*g)
                l, m, u, v = i, j, f, g
                i, j, f, g = ii, jj, ff, gg
            r = i*i+j*j
            k = a+(2*b+3*eps*r)*r
            xx += weight*(l+i+h*f)
            yy += weight*(m+j+h*g)
            pp += weight*(u+f-h*(k*i+gamma*f))
            qq += weight*(v+g-h*(k*j+gamma*g))
        x, y, p, q = xx, yy, pp, qq
        yield x, y, p, q


def _expect(v, status, value):
    require(v.status == status, f"expected {status}, got {v}")
    if status == OK:
        require(v.coefficients == value, f"expected {value}, got {v.coefficients}")
    else:
        require(not v.coefficients, "coefficient exported on abstention or fault")
        require(v.metrics["reason"] == value, f"expected {value}, got {v.metrics['reason']}")


def controls():
    def case(xs, sigma=0):
        return identify(_measure(xs, sigma, 12345), sigma)

    _expect(case(top()), OK, (1, 2, 4))
    _expect(case(top((1, 2.001, 4))), LOW, "rational mismatch")
    _expect(case(top((1, Q(25, 24), 4)), 1e-5), LOW, "spectral conditioning")
    _expect(case(orbit(), 1e-2), LOW, "rational resolution")
    _expect(case(orbit(), 1e-4), LOW, "damping resolution")
    _expect(case(orbit((1.5, 1.75), n=6400), 4e-5), LOW, "sextic resolution")
    _expect(case(orbit(gamma=1e-5), 1e-4), FAULT, "secular")
    _expect(case(orbit(eps=2e-4), 1e-4), FAULT, "virial")
    _expect(identify([(0, 0, 0)]*257, 0), LOW, "excitation")

    # An unmodelled anisotropic oscillator, with all three axes excited.
    wrong = []
    for i in range(1601):
        t = i/HZ
        wrong.append(tuple(round(S*x) for x in
                           (math.cos(t), 0.8*math.cos(2*t), 0.6*math.cos(3*t),
                            -math.sin(t), -1.6*math.sin(2*t), -1.8*math.sin(3*t))))
    wrong_v = identify(wrong, 0)
    require(wrong_v.status != OK and not wrong_v.coefficients, "wrong family accepted")

    x = _measure(top(), 0, 12345)
    x[-2] = tuple(round(c*1.0000001) for c in x[-2])
    _expect(identify(x, 0), FAULT, "Casimir")

    x = _measure(orbit(), 0, 12345)
    _expect(identify(x, 0), OK, (2, 1))
    x[-1] = (x[-1][0]+10000, *x[-1][1:])
    _expect(identify(x, 0), FAULT, "integrated dynamics")

    for invalid in ([(1, 2, 3)]*256, [(0., 0, 0)]*257, [(17*S, 0, 0)]*257):
        try:
            identify(invalid, 0)
        except ValueError:
            continue
        raise RuntimeError("accepted invalid trace")
    return {"wrong_family": wrong_v.status, "holdout_tampering": "rejected"}


def noise():
    families = [
        ("top", top, (1, 2, 4)),
        ("fractional_top", top, (1, Q(3, 2), Q(7, 2))),
        ("orbit", orbit, (2, 1)),
        ("fractional_orbit", orbit, (Q(3, 2), Q(7, 4))),
    ]
    report = {}
    for name, simulator, coeff in families:
        states = list(simulator(coeff))
        sweep = []
        for sigma in (0, 1e-6, 1e-4, 1e-3, 1e-2):
            exact = wrong = low = fault = clipped_accepts = 0
            for k in range(8):
                xs = _measure(states, sigma, 7000+31*k)
                v = identify(xs, sigma)
                exact += int(v.status == OK and v.coefficients == coeff)
                wrong += int(v.status == OK and v.coefficients != coeff)
                low += int(v.status == LOW)
                fault += int(v.status == FAULT)
                if sigma > 1e-4:
                    clipped = identify(xs, 1e-4)
                    clipped_accepts += int(clipped.status == OK)
            require(wrong == 0 and fault == 0 and clipped_accepts == 0, f"{name} {sigma}")
            if sigma <= 1e-6 or (simulator is top and sigma == 1e-4):
                require(exact == 8, f"clean recovery failed {name} {sigma} ({exact}/8)")
            else:
                require(low == 8, f"unresolved {name} should abstain {sigma}")
            sweep.append(dict(sigma=sigma, exact=exact, false_snaps=wrong, abstained=low,
                              clipped_accepts=clipped_accepts if sigma > 1e-4 else None))
        report[name] = sweep
    return report


def gaps():
    sweep = []
    for d in (4, 8, 12, 24):
        coeff = (1, 1+Q(1, d), 4)
        v = identify(_measure(top(coeff), 1e-5, 12345), 1e-5)
        if d == 24:
            _expect(v, LOW, "spectral conditioning")
        else:
            _expect(v, OK, coeff)
        sweep.append(dict(delta=str(Q(1, d)), status=v.status,
                          kappa_upper=round(float(v.metrics["gap_kappa_upper"]), 6),
                          coeff=list(map(str, v.coefficients))))
    return sweep


def _record(v):
    result = dict(status=v.status, reason=v.metrics.get("reason", "resolved"))
    for key in ("secular_z2", "virial_z2", "gamma_floor2", "sextic_floor2"):
        if key in v.metrics:
            result[key[:-1]] = float(format(math.sqrt(v.metrics[key]), ".8g"))
            if key.endswith("_floor2"):
                result[key] = str(v.metrics[key])
    return result


def stealth():
    def trial(gamma=0., eps=0.):
        # The first decision uses the adversary's 32-second observation span.
        # If inconclusive, get additional observations and repeat on the prefix + tail.
        xs = _measure(orbit(gamma=gamma, eps=eps), 1e-4, 12345)
        v = identify(xs, 1e-4)
        run = {"1601": _record(v)}
        if v.status == LOW:
            extended = _measure(orbit(gamma=gamma, eps=eps, n=32000), 1e-4, 12345)
            require(extended[:len(xs)] == xs, "changed observations on extension")
            v = identify(extended, 1e-4)
            run["32001"] = _record(v)
        if gamma >= 1e-7:
            _expect(v, FAULT, "secular")
        elif eps >= 1e-5:
            require(v.status == FAULT and v.metrics["virial_z2"] > 25, f"missed {eps}")
        else:
            # Deliberate below-grid probes quantify false acceptance.
            _expect(v, OK, (2, 1))
        return run

    report = {"clean": trial()}
    for name, grid in (("gamma", (1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3)),
                       ("eps", (1e-6, 1e-5, 5e-5, 1e-4, 2e-4, 1e-3, 1e-2))):
        rows = {str(value): trial(**{name: value}) for value in grid}
        report[name] = dict(trials=rows, first_fault=min(
            value for value in grid if any(r["status"] == FAULT for r in rows[str(value)].values())))
    return report


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--quick"]):
        raise SystemExit("usage: test_discovery.py [--quick]")
    results = {"controls": controls()}
    if not sys.argv[1:]:
        results.update(noise=noise(), anisotropy=gaps(), stealth=stealth())
    print(json.dumps(results, sort_keys=True))
