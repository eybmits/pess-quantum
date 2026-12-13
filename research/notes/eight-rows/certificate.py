"""Exact numerical bounds for the research note. Python 3.9+.
These assert the arithmetic inequalities, not the mathematical algorithm.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
if not __debug__:
    raise SystemExit("Run without -O")

def less_than_power(x,p):
    """Check x < 2**p exactly for positive rational x and rational p."""
    assert F(x)**p.denominator < F(2)**p.numerator

def wide_law(tilt):
    words=[w for w in product((0,1),repeat=8) if 3<=sum(w)<=5]
    assert len(words)==182
    prob={w:F(1,182) if not tilt else F(1,140 if sum(w)==4 else 224)
          for w in words}
    assert sum(prob.values())==1
    return prob

def verify(tilt,slack=False,rare=False):
    if rare:
        assert tilt
        f=F('.3061'); t=F('.2397875'); L=F('7.4288')
        beta=u=F(1)
    elif tilt:
        f=F('.30'); t=F('.2375'); L=F('7.4288')
        u=F('.985') if slack else F('.995')
        beta=F(1) if slack else 2-u
    else:
        f=F('.2712'); t=F('.2267'); L=F('7.50779')
        u=beta=F(1)
    assert (2+6*f)/16==t
    law=wide_law(tilt)
    cp=sum(p*p for p in law.values())
    less_than_power(cp,-L)
    prob_sum=[sum(p for w,p in law.items() if sum(w)==k) for k in (3,4,5)]
    less_than_power(sum(p*p for p in prob_sum),F('-1.3'))
    if tilt:assert prob_sum==[F(1,4),F(1,2),F(1,4)]
    squared={w:p*p/cp for w,p in law.items()}
    for m in range(1,5):
        moment=sum(p*2**sum(w[2*i]!=w[2*i+1] for i in range(m))
                   for w,p in squared.items())
        less_than_power(moment,F('.66')*m)
    mismatch=sum(p for w,p in squared.items() if w[0]!=w[1])
    assert max(mismatch,1-mismatch)<F(3,5)
    less_than_power(F(4,5),F('-.3'))
    less_than_power(70,F('6.13'))
    assert f*F('6.13')+(1-f)-11*t<0
    assert 5*t-u<t and 3*t<u and 2*beta+3*t-3*u<0
    print('Exceptional fraction' if rare else 'Smoothed' if tilt else 'Uniform','u',float(u),'wide fraction',f,'time',float(t))
    print('  wide collision probability',cp,'lower exponent',float(L))
    print('  upper exponents: root nonzero, root zero, boundary',
          float(5*t-u),float(f*F('6.13')+1-f-11*t),float(2*beta+3*t-3*u))
    if rare:
        assert t<F('.2398')
        assert u-4*t>F('.02409') and 3*u-3*t-2*beta>F('.02409')
        assert t-(f*F('6.13')+(1-f)-11*t)>F('.02409')
        less_than_power(F(15,16),F('-.09'))
    # Enumerate feasible (possibly overinclusive) subspace dimensions.
    for dep in (0,1):
        checked=[]
        for r in range(dep,8+dep):
            for c in range(max(dep,r-4),min(3+dep,r)+1):
                for e in range(max(dep,c-2),min(1+dep,c)+1):
                    if r==0:continue
                    w8=r+L-8
                    if max(2*c,4*e)>r:w8+=F('.3')
                    w2=max(F(r,4),F(c,2),F(e))
                    if dep:
                        w8=max(w8,F('1.3'))
                        if c==4:w8=max(w8,L-(8-r)*F('.66'))
                        w2=max(w2,F(5,4) if r>=2 else F(1),
                               (None,F(1),F(3,2),F(7,4),F(2))[c])
                    gain=f*w8+(1-f)*w2
                    loss=2*beta-(2-dep)*u+t*(r+c+e-3*dep)
                    assert gain-loss>F(1,100000),(dep,r,c,e,gain,loss)
                    checked.append((gain-loss,(r,c,e)))
        margin,dims=min(checked)
        if rare:assert margin>F('.02409')
        print('  dependent' if dep else '  independent','cases',len(checked),
              'tightest (r,c,e)',dims,'minimum certified slack',float(margin))
def cross_checks():
    for v in product(range(4),repeat=4):
        size=len(set(v))
        diff=sum(a!=b for a in v[:2] for b in v[2:])
        assert diff>=(0,0,2,3,4)[size]
    for k in range(1,8):
        for j in range(max(0,k-4),min(k,4)+1):
            # One colour occupies j left columns and k-j right columns.
            assert j*(4-(k-j))+(4-j)*(k-j)>=4

if __name__=='__main__':
    cross_checks()
    verify(False)
    verify(True)
    verify(True,True)
    verify(True,rare=True)
    print('All strict bounds passed using integer and rational arithmetic.')
