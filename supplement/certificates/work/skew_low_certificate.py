"""Rational interval check for the low-support skew-shell table budgets.

Witness group fractions are integers divided by 10^7. The conditional pivot
probabilities are integers divided by 1000. No floating-point operation enters
a check. The auxiliary logarithm uses the rational atanh series.
"""
import json
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

from mixed_channel_bounds import log_interval


D = F(".70584")
LMAX = 1 - D
BUDGET = F(".35293")
SCALE = 10**15
LN2_LO, LN2_HI = log_interval(F(2))


@lru_cache(maxsize=None)
def neglog(p):
    """Outward-rounded rational interval for minus log_2(p), 0<p<=1."""
    assert 0 < p <= 1
    lo, hi = log_interval(p)
    lower = (-hi / LN2_HI) * SCALE
    upper = (-lo / LN2_LO) * SCALE
    return F(lower.numerator // lower.denominator, SCALE), F(
        -(-upper.numerator // upper.denominator), SCALE)


def entropy(p):
    assert sum(p) == 1 and min(p) >= 0
    return tuple(sum(v * neglog(v)[side] for v in p if v) for side in range(2))


def hb(p):
    return entropy((p, 1-p))


def cross_upper(p, mid):
    """Cross entropy bounds entropy by nonnegativity of relative entropy."""
    assert sum(p) == sum(mid) == 1
    return sum(v * neglog(w)[1] for v, w in zip(p, mid) if v)


def domain(s, b, x, y):
    u = s / 2
    w = (1-s)*b + u*(1+x-y)
    return ((1-w, w),
            (u*y, (1-s)*(1-b) + u*(1-y), (1-s)*b + u*(1-x), u*x))


def marginals(p, piv):
    mu = sum(q*z for q, z in zip(p, piv))
    correction = [F(0)] * (1+len(p))
    for i, (q, z) in enumerate(zip(p, piv)):
        correction[i] += q*z
        correction[i+1] += q*(1-z)
    return ((1-mu, mu), correction)


def side_bounds(p0, p1, groups):
    """Upper bound marginal entropies and diameter, lower bound conditional entropy."""
    assert sum(g[0] for g in groups) == 10**7
    a = r = z = diameter = F(0)
    mid = [(u+v)/2 for u, v in zip(p0, p1)]
    for numerator, raw in groups:
        weight = F(numerator, 10**7)
        piv = [F(v, 1000) for v in raw]
        assert weight > 0 and len(piv) == len(mid) and all(0 <= v <= 1 for v in piv)
        ap_mid, zp_mid = marginals(mid, piv)
        aa, rr, zz, dd = [], [], [], []
        for p in (p0, p1):
            ap, zp = marginals(p, piv)
            aa.append(cross_upper(ap, ap_mid))
            zz.append(cross_upper(zp, zp_mid))
            rr.append(sum(q*hb(v)[0] for q, v in zip(p, piv)))
            dd.append(2*sum(q*min(v, 1-v) for q, v in zip(p, piv)))
        # Every distribution considered is affine in s, so its cross entropy
        # against a fixed midpoint law attains its maximum at an endpoint.
        a += weight * max(aa)
        r += weight * min(rr)
        z += weight * max(zz)
        diameter += weight * max(dd)
    return a, r, z, diameter


def verify(record):
    lo, hi, b, x, y, Q, RA, RB = (
        F(record[key]) for key in ("lo", "hi", "b", "x", "y", "q", "ra", "rb"))
    assert F(".17") <= lo < hi <= F(".451")
    assert 0 < b < 1 and 0 < x < 1 and 0 < y < 1
    assert 0 < RA < Q and 0 < RB < Q
    theta = (x+y)/2
    assert 0 < theta < F(1,2)
    rho = 1-2*theta
    theta_eff = (1-rho*rho)/(1+rho*rho+2*LMAX)
    noise_gain = (1-D)*theta_eff
    gains, via_cap, via_noise = [], [], []
    for s in (lo, hi):
        gain = (1-s)*(hb(b)[0]-1)+s*(hb(x)[0]+hb(y)[0])/2
        gains.append(gain)
        via_cap.append(gain-(s*(1+LMAX)-(1-D)))
        via_noise.append(gain-(s*hb(theta)[1]-noise_gain))
    gain_lo = min(gains)
    # Both estimates hold everywhere, and both expressions are affine in s.
    gain_minus_degree_lo = max(min(via_cap), min(via_noise))
    assert Q < D + gain_minus_degree_lo
    costs = [RA, RB]
    corrections = []
    diameters = []
    for i, R in enumerate((RA, RB)):
        a, r, z, diameter = side_bounds(
            domain(lo, b, x, y)[i], domain(hi, b, x, y)[i], record["groups"][i])
        assert a < Q and R < r and diameter < F(".24") < 1-D
        costs.append(a-R)
        corrections.append(z-R)
        diameters.append(diameter)
    c_a, c_b = corrections
    costs.extend(((c_a+c_b+Q-D-gain_lo)/2,
                  c_a+Q-D-gain_minus_degree_lo, c_b+Q-D-gain_lo))
    assert max(costs) < BUDGET, (lo, hi, max(costs))
    return max(costs), max(diameters), min(RA,RB), theta


if __name__ == "__main__":
    witness = Path(__file__).with_name("skew_low_witnesses.json")
    records = json.loads(witness.read_text(), parse_float=str)
    assert F(records[0]["lo"]) == F(".17") and F(records[-1]["hi"]) == F(".451")
    assert all(F(a["hi"]) == F(b["lo"]) for a,b in zip(records, records[1:]))
    result = [verify(r) for r in records]
    print("Validated support intervals:", len(records))
    print("Maximum rate, maximum diameter, minimum inner rate, minimum noise:")
    print(float(max(v[0] for v in result)), float(max(v[1] for v in result)),
          float(min(v[2] for v in result)), float(min(v[3] for v in result)))
