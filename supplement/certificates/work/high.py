"""Certify biased-noise matching schedules with ordinary tables, exactly on closed intervals."""
from fractions import Fraction as F
import json
from pathlib import Path
from skew_low_certificate import neglog, hb, domain, marginals, cross_upper


def cross(p, r, upper):
    return sum(a*neglog(b)[int(upper)] for a,b in zip((p,1-p),(r,1-r)) if a)


def side_stats(pairs, groups):
    midpoint = [(a+b)/2 for a,b in zip(*pairs)]
    a = cond = z = diameter = plotkin = F(0)
    assert sum(w for w,_ in groups) == 10**8
    for w, row in groups:
        scale = F(w,10**8)
        piv = [F(k,1000) for k in row]
        assert len(row) == len(midpoint) and scale>0 and min(piv)>=0 and max(piv)<=1
        am,zm=marginals(midpoint,piv)
        sides=[marginals(p,piv) for p in pairs]
        a += scale*max(cross_upper(pa,am) for pa,pz in sides)
        z += scale*max(cross_upper(pz,zm) for pa,pz in sides)
        cond += scale*min(sum(m*hb(r)[0] for m,r in zip(p,piv)) for p in pairs)
        diameter += scale*max(sum(2*m*min(r,1-r) for m,r in zip(p,piv)) for p in pairs)
        plotkin += scale*max(sum(2*m*r*(1-r) for m,r in zip(p,piv)) for p in pairs)
    return a,cond,z,diameter,plotkin


def check(row, d, t):
    lo,hi,b,x,y,x0,v,Q,ra,rb=[F(str(row[k])) for k in ('lo','hi','b','x','y','x0','v','q','ra','rb')]
    y0=1-2*b+x0
    assert 0<lo<hi<=1 and 0<b<1 and 0<=x<1 and 0<=y<1 and 0<=x0<1 and 0<=y0<1
    assert (not x or x0) and (not y or y0) and 0<=v<1-d
    p0=y0/(2*(1-b));p1=x0/(2*b)
    assert 0<=p0<=1 and 0<=p1<=1
    rho2=(1-b)*(1-2*p0)**2+b*(1-2*p1)**2
    theta=(1-rho2)/(1+rho2)
    assert 0<theta<F(1,2)
    alpha=1+v
    e=(cross(x,x0,True)+cross(y,y0,True)-hb(x)[0]-hb(y)[0])/2
    gain=[];spread=[]
    for s in (lo,hi):
        gain.append(alpha*((1-s)*(hb(b)[0]-1)+s*(hb(x)[0]+hb(y)[0])/2))
        w=(1-s)*b+s*(1+x-y)/2
        loss=alpha*s*e
        assert 2*loss<(1-d)*theta+(1-theta)*v
        spread.append(alpha*(cross(w,b,False)-1)-2*loss+(1-d)*theta+(1-theta)*v)
    g=min(gain); u=min(spread)
    assert Q<d+u
    rates=[];cs=[]
    for i,R in enumerate((ra,rb)):
        p=[domain(s,b,x,y)[i] for s in (lo,hi)]
        a,cond,z,diam,plotkin=side_stats(p,row['groups'][i]);
        assert 0<R<alpha*cond and alpha*a<Q
        assert (v==0 and diam<1-d) or plotkin<F('.165')
        rates.extend((R,alpha*a-R));cs.append(alpha*z-R)
    ca,cb=cs
    rates += [(ca+cb+Q-d-g-2*v)/2,ca+Q-d-u-v,cb+Q-d-g-v]
    assert max(rates)<t,(lo,hi,v,float(max(rates)))
    return max(rates)


def run_chart(name):
    spec=json.loads(Path(__file__).with_name(name).read_text()); d=F(spec['d']);t=F(spec['t'])
    for band in spec['bands']:
        rows=band['rows'];v=F(band['v']);lo=F(band['lo']);hi=F(band['hi']);
        assert F(str(rows[0]['lo']))==lo and F(str(rows[-1]['hi']))==hi
        assert all(F(str(r['v']))==v for r in rows)
        assert all(row['hi']==nxt['lo'] for row,nxt in zip(rows,rows[1:]))
        cost=max(check(row,d,t) for row in rows)
        print(f'{len(rows)} intervals, [{lo},{hi}], inactive extension {v}, cost <= {float(cost):.10f}')
    return spec


if __name__=='__main__':
    run_chart('high_19_70.json')
