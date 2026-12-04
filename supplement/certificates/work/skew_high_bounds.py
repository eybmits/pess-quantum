"""Verify the high-support shell parameters, using only rational arithmetic."""

from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path
from mixed_channel_bounds import log_interval


DYAD = 2**43
D = F('.70584')
T = F('.35293')
LN2 = log_interval(F(2))


@lru_cache(maxsize=None)
def entropy_piece(p):
    if p == 0:
        return F(0), F(0)
    assert 0 < p <= 1
    a, b = log_interval(p)
    low, high = -p*b/LN2[1], -p*a/LN2[0]
    return F((low*DYAD).__floor__(), DYAD), F((high*DYAD).__ceil__(), DYAD)


def entropy(p):
    assert sum(p) == 1
    pieces = list(map(entropy_piece, p))
    return tuple(map(sum, zip(*pieces)))


def binary(x):
    return entropy((x, 1-x))


def rates(side, s, v):
    z = s*v/2
    return [F('.5')+z, F('.5')-z] if side == 0 else [z, F('.5')-z, F('.5'), F(0)]


def row_stats(px, enc):
    assert len(px) == len(enc)
    conditional = F(0)
    discrepancy = F(0)
    pu = F(0)
    pz = [F(0)]*(len(px)+1)
    for i, (p, u) in enumerate(zip(px, enc)):
        conditional += p*binary(u)[0]
        pu += p*u
        pz[i] += p*u
        pz[i+1] += p*(1-u)
        discrepancy += 2*p*min(u, 1-u)
    return binary(pu)[1], conditional, entropy(pz)[1], discrepancy


def interval_stats(groups, left, right, v, side):
    assert sum(mass for mass, _ in groups) == 1
    width = right-left
    stats = [F(0)]*4
    for mass, enc in groups:
        a = row_stats(rates(side, left, v), enc)
        b = row_stats(rates(side, right, v), enc)
        # H(U),H(Z) have |H''| <= 1/(ln(2)*left^2) < 8.
        upper = [max(a[0], b[0])+width**2, min(a[1], b[1]),
                 max(a[2], b[2])+width**2, max(a[3], b[3])]
        stats = [total+mass*h for total, h in zip(stats, upper)]
    return stats


def check_tables(stats, r, q):
    for a, cond, _, radius in stats:
        assert a < q and cond > r
        assert radius < F('.203') < 1-D
    return (max(r, stats[0][0]-r, stats[1][0]-r),
            stats[0][2]-r, stats[1][2]-r)


def verify_asymmetric(row):
    left, right, v, q, r = (row[k] for k in ('lo','hi','v','Q','R'))
    assert left >= F('.4365') and right > left
    assert 1/(LN2[0]*left**2) < 8 and 0<v<F('.2')
    stats = [interval_stats(groups, left, right, v, side)
             for side, groups in enumerate(row['rows'])]
    prep, ca, cb = check_tables(stats, r, q)
    gain_lo, gain_hi = binary(v)
    full_gain_hi = binary(v/2)[1]
    g = left*gain_lo/2
    theta = (1-(1-v)**2)/(1+(1-v)**2)
    assert 0 < theta < F(1,2)
    # G - D_A (exponents, excluding inactive bits) is (G-G0)+u.
    # The per-support difference G-G0 is always negative.
    assert gain_hi/2 < binary(v/2)[0]
    left_spread = (1-D)*theta + right*(gain_lo/2-full_gain_hi)
    assert q < D+left_spread
    return max(prep, (ca+cb+q-D-g)/2, ca+q-D-left_spread, cb+q-D-g)


def verify_symmetric():
    # The existing one-sided parameter point for s in [.60,1].
    k, r, q = map(F, ('.03','.35175','.704'))
    groups_a = [('.447', ('0','.125')), ('.421',('.075','.9')), ('.132',('.075','.925'))]
    groups_b = [('.066', ('0','0','.075','.85')), ('.378', ('0','0','.1','1')),
                ('.556', ('0','.1','.9','1'))]
    stats = []
    for groups, px in ((groups_a, [F('.5')]*2), (groups_b, [k/2,(1-k)/2,(1-k)/2,k/2])):
        acc = [F(0)]*4
        for weight, enc in groups:
            piece = row_stats(px, list(map(F,enc)))
            acc = [a+F(weight)*b for a,b in zip(acc,piece)]
        stats.append(acc)
    prep, ca, cb = check_tables(stats, r, q)
    g = F('.6')*binary(k/F('.6'))[0]
    rho = 1-2*k
    left_spread = (1-D)*(1-rho*rho)/(1+rho*rho)
    assert q < D+left_spread
    assert (1-(1-2*k/F('.6'))**2)/(1+(1-2*k/F('.6'))**2) < F(1,2)
    return max(prep,(ca+cb+q-D-g)/2,ca+q-D-left_spread,cb+q-D-g)


if __name__ == '__main__':
    rows = json.loads(Path(__file__).with_name('skew_high_rows.json').read_text(),
                      parse_float=F, parse_int=F)
    assert rows[0]['lo'] == F('.4365') and rows[-1]['hi'] == F('.6')
    assert all(a['hi'] == b['lo'] for a,b in zip(rows,rows[1:]))
    costs = [verify_asymmetric(row) for row in rows]
    symmetric_cost = verify_symmetric()
    assert max(*costs, symmetric_cost) < T
    assert D/2 < T
    print(f'{len(rows)} asymmetric intervals, [0.4365, 0.60]: {float(max(costs)):.10f}')
    print(f'symmetric interval, [0.60, 1]: {float(symmetric_cost):.10f}')
    print(f'each time exponent < {T}; composition target {float(T/(2-D)):.12f}')
