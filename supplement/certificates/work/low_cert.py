"""Exact costs for the fractional-moment, minimal-direction face construction."""
from fractions import Fraction as F
import json
from pathlib import Path
import skew_low_certificate as base


def symbol_law(s,b,x,y,alpha):
    a=s*alpha; v=s*(1-alpha); w=(1-s)*b+a*x+v*(1-y)
    return ((1-w,w),(v*y,(1-s)*(1-b)+v*(1-y),(1-s)*b+a*(1-x),a*x))


def verify(row, d, budget, moment, support_floor=F('.165'), support_ceiling=F('.61')):
    lo, hi, b, x, y, q, ra, rb = [F(row[key]) for key in ('lo','hi','b','x','y','q','ra','rb')]
    assert support_floor <= lo < hi <= support_ceiling
    assert 0 < b < 1 and 0 < x < 1 and 0 < y < 1
    assert 0 < ra < q and 0 < rb < q and 0 < moment <= 1
    alpha=F(row.get("alpha",F(1,2)))
    assert 0<alpha<1
    p=alpha*x+(1-alpha)*y
    sign_cost=hi*(1-base.hb(alpha)[0])
    rho2 = (1-2*p)**2
    assert 0 < p < F(1,2)
    # The schedule may also be used with the stricter support-dependent ceiling
    # on the inactive dimension; otherwise every possible inactive dimension is allowed.
    max_l = F(row.get('max_l', 1-d))
    assert 0 <= max_l <= 1-d
    gain = min((1-s)*(base.hb(b)[0]-1)+s*(alpha*base.hb(x)[0]+(1-alpha)*base.hb(y)[0]) for s in (lo,hi))
    worst_degree = F(-2)
    cells = int(row.get("cells",80))
    assert 1 <= cells <= 2000
    if row.get("mgl",False):
        from low_entropy_cert import output_deficit
    for i in range(cells):
        left, right = max_l*i/cells, max_l*(i+1)/cells
        theta = (1-rho2)/(1+right+moment*(rho2+right))
        v = max(-left, hi*(1+right)/2-(1-d))
        # On this chart v may be positive. As (1-d)+v >= 0, the expression is decreasing in theta.
        cap = hi*(1+right)-(1-d)
        noise = hi*base.hb(p)[1] - (1-d)*theta + (1-theta)*v
        # Holder's estimate for deleting active nonsingletons requires this strict slack.
        assert (1-theta)*((1-d)+v) < 1-d
        if row.get("mgl", False):
            tau=((1-d)+v)/(1+left)
            mgl=hi*base.hb(p)[1]-(1-d)+right*tau+output_deficit(tau,rho2)
            noise=min(noise,mgl)
        worst_degree = max(worst_degree,min(cap,noise))
    assert q < d+gain-worst_degree-sign_cost
    costs=[ra, rb]; addresses=[]
    for side, r in enumerate((ra,rb)):
        a, cond, z, diameter = base.side_bounds(symbol_law(lo,b,x,y,alpha)[side],symbol_law(hi,b,x,y,alpha)[side],row['groups'][side])
        assert a < q and r < cond and diameter < 1-d
        costs.append(a-r); addresses.append(z-r)
    ca,cb=addresses
    costs.extend(((ca+cb+q-d-gain)/2,ca+q-d-gain+worst_degree,cb+q-d-gain))
    costs=[v+sign_cost for v in costs]
    assert max(costs) < budget, (lo,hi,max(costs),budget)
    return max(costs)


def main():
    import sys
    data=json.loads(Path(sys.argv[1]).read_text(),parse_float=str)
    d,t,u=map(F,[data['d'],data['t'],data['moment']]);rows=data['rows']
    assert all(F(a['hi'])==F(b['lo']) for a,b in zip(rows,rows[1:]))
    results=[verify(r,d,t,u) for r in rows]
    print('Fractional-moment face charts',rows[0]['lo'],rows[-1]['hi'],len(rows),float(max(results)))

if __name__=='__main__':
    main()
