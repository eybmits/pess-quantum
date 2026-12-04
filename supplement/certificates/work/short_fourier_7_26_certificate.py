"""Check every tilted-Fourier layer and both modular deficit ranges with rational arithmetic."""
import json
from fractions import Fraction as F
from pathlib import Path
from skew_low_certificate import neglog, hb, cross_upper
from short_bounds import bound_interval


def logup(x):
    if x <= 1:
        return -neglog(x)[0]
    return neglog(1/x)[1]


def loglo(x):
    if x <= 1:
        return -neglog(x)[1]
    return neglog(1/x)[0]


def divergence_lower(w, p):
    if w == p: return F(0)
    terms=[(w,p),(1-w,1-p)]
    return sum(x*loglo(x/y) for x,y in terms if x)


def marginal(w,s,v):
    u=(1-w)*s+w*(1-v)
    return (u,1-u), ((1-w)*s,(1-w)*(1-s)+w*(1-v),w*v)


def check(row, p, base, b):
    left,right=F(row['i'],100000),F(row['j'],100000)
    assert 0<left<right<=F(1,2)
    amid=(left+right)/2
    weight=sum(g[0] for g in row['rows']); assert weight==10**8
    ac=zc=rc=dc=F(0)
    for mass,sm,vm in row['rows']:
        s,v=F(sm,1000),F(vm,1000); assert 0<=s<=1 and 0<=v<=1 and mass>0
        u0,z0=marginal(amid,s,v)
        aa=[];zz=[];rr=[];dd=[]
        for w in [left,right]:
            u,z=marginal(w,s,v);aa.append(cross_upper(u,u0));zz.append(cross_upper(z,z0));rr.append((1-w)*hb(s)[0]+w*hb(v)[0]);dd.append(2*((1-w)*min(s,1-s)+w*min(v,1-v)))
        m=F(mass,10**8); ac+=m*max(aa);zc+=m*max(zz);rc+=m*min(rr);dc+=m*max(dd)
    inner=F(row['R'],10**8)
    assert 0<inner<rc, (left,right,inner,rc)
    assert b*dc<F('.174')<F('.175')
    correction=zc-inner
    query=correction/2
    # convexity of D(w||p), with minimum at p, supplies a uniform lower bound
    d=divergence_lower(min(max(p,left),right),p)
    return b*max(inner,ac-inner),b*query,base+b*(query-d/2)


def main():
    goal=F(7,26); b=F('.72'); a=F('.65'); lam=F('.308'); fcut=F('.78');p=lam**2/(1+lam**2)
    # Weighted AM--GM gives |W_lam| >= 2^(-base0 m) |W|^a.
    base0=(logup(1+lam**2)-(1-a)*loglo((1-lam)**2/(1-a))-a*loglo(lam/a))/2
    base=b*base0+(F(1,2)-b*a)*fcut
    rows=json.loads(Path(__file__).with_name('short_fourier_7_26_rows.json').read_text()); assert rows[0]['i']==4400 and rows[-1]['j']==50000 and all(a['j']==b['i'] for a,b in zip(rows,rows[1:]))
    rates=[check(r,p,base,b) for r in rows]; maxima=list(map(max,zip(*rates)))
    small=b*hb(F('.044'))[1]; print('tilted base, literal low-layer table, maxima of prep, layer search, amplified layer search:',float(base),float(small),*(float(v) for v in maxima));
    for i,name in enumerate(['prep','single','amp']):
        ix=max(range(len(rows)),key=lambda j:rates[j][i]); print(name,rows[ix]['i'],rows[ix]['j'],float(rates[ix][i]))
    v,r=F('.5381'),F('.11'); h0,h1=hb(r); assert h1<F(1,2) and hb(2*r)[1]/2+r<1-h1
    regular=(v*(1-h0),v*(1+r)/2+(F(1,2)-v)*fcut,(1-v*(1-r))/2)
    print('large deficit window and final target recovery:',*(float(v) for v in regular))
    assert max(*maxima,base,small,*regular)<goal
    assert F('.2663')<goal

if __name__=='__main__':main()
