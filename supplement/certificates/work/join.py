"""Join the ordinary-memory support charts and check the integer QRACM composition."""
from fractions import Fraction as F
import json
from pathlib import Path

import high as high
import low_cert as low
from skew_low_certificate import hb, entropy

BASE = Path(__file__).parent


def intervals_cover(intervals, start, end):
    right = start
    for lo, hi in sorted(intervals):
        if lo > right:
            break
        right = max(hi, right)
    return right >= end


def verify_scheme(tag):
    d, t = {
        '19_70': (F(19, 27), F(19, 54)),
        '13_48': (F(26, 37), F(13, 37)),
        '10_37': (F(40, 57), F(20, 57)),
    }[tag]
    low_bands = []
    suffixes = ('', '_local', '_mid') if tag=='10_37' else ('', '_ext')
    for suffix in suffixes:
        data = json.loads((BASE / f'low_{tag}{suffix}.json').read_text(), parse_float=str)
        rows = data['rows']
        assert (F(data['d']), F(data['t'])) == (d, t) and rows
        assert all(F(a['hi']) == F(b['lo']) for a,b in zip(rows,rows[1:]))
        assert all(F(r.get('max_l', 1-d)) == F(rows[0].get('max_l', 1-d)) for r in rows)
        worst = max(low.verify(row, d, t, F(data['moment'])) for row in rows)
        low_bands.append((F(rows[0].get('max_l', 1-d)), F(rows[0]['lo']), F(rows[-1]['hi'])))
        print('Face', tag, rows[0]['lo'], rows[-1]['hi'], 'rate upper bound', float(worst))
    data = high.run_chart(f'high_{tag}.json')
    assert (F(data['d']),F(data['t'])) == (d,t)
    high_bands = [(F(b['v']),F(b['lo']),F(b['hi'])) for b in data['bands']]
    Lcuts = sorted({F(0), 1-d} | {b[0] for b in low_bands + high_bands})
    for left,right in zip(Lcuts, Lcuts[1:]):
        faces = [(a,b) for lim,a,b in low_bands if lim>=right]
        matches = [(a,b) for v,a,b in high_bands if v<=left]
        # Need one overlap of positive width; minimal face descent can then go
        # anywhere between the short finder and that transition.
        cuts = sorted({v for pair in faces+matches for v in pair})
        assert any(intervals_cover(faces, F('.17'), b) and intervals_cover(matches, a, F(1))
                   for a,b in zip(cuts,cuts[1:]) if b>a and a>F('.17'))
    c=t/(2-d)
    assert d==2*t and F('.2663')<c and F('.3372')<t
    print('Ordinary RAM modular and integer exponents:', t, c)


def mixed_qracm(beta, threshold, groups, goal):
    threshold=F(threshold)
    width=pivot_hi=pivot_lo=rep_hi=rep_lo=corr_hi=diameter=F(0)
    for gm,si,vi in groups:
        g,s,v=map(F,(gm,si,vi))
        width+=g
        a=hb((1+s-v)/2); R=[(x+y)/2 for x,y in zip(hb(s), hb(v))]
        Z=entropy((s/2,1-(s+v)/2,v/2))
        pivot_lo+=g*a[0];pivot_hi+=g*a[1]
        rep_hi+=g*R[1];rep_lo+=g*R[0];corr_hi+=g*Z[1]
        diameter+=g*(min(s,1-s)+min(v,1-v))
    assert diameter<F('.175')*width and width<threshold
    excess=pivot_hi+corr_hi-rep_lo-width
    tau=max(1-threshold,(1-pivot_lo)/3)
    assert tau < threshold-pivot_hi
    rates=[beta*threshold,F('.2663')*width,rep_hi,pivot_hi-rep_lo,tau+excess/2]
    assert max(rates)<goal
    print('Mixed QRACM global rates:', *(float(x) for x in rates), 'bound',goal)


def integer_qracm(beta, threshold, block, radius, goal):
    a,h,p = map(F, (threshold,block,radius))
    sample_rate=(1-h)/3
    assert hb(p)[1]<F(1,2)
    assert hb(2*p)[1]/2+p < 1-hb(p)[1]
    assert sample_rate>=1-a and sample_rate < a-h
    rates=[a*beta,h*(1-hb(p)[0]),h*p/2+sample_rate]
    assert max(rates)<goal
    print('QRACM integer exponents:', *(float(v) for v in rates), 'bound',goal)


if __name__=='__main__':
    verify_scheme('10_37')
    integer_qracm(F(27,100), '.804','.412','.1015',F(5,23))
    mixed_qracm(F(27,100),'.8005',[('.5169','.926','0'),('.2834','.06','.05')],F(8,37))
