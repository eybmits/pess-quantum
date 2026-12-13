"""Rigorous rational bounds for the sparse-extra-bit construction, Python 3.9+."""
from itertools import product
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions (no -O).")

@lru_cache(None)
def log_small(x):
    assert isinstance(x,F) and 1<=x<=2
    z=(x-1)/(x+1)
    lo=2*sum(z**i/i for i in range(1,63,2))
    return lo,lo+2*z**63/(63*(1-z*z))

@lru_cache(None)
def log2_bounds(x):
    x=F(x)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<F(2)**k:k-=1
    a,b=log_small(x/F(2)**k)
    c,d=log_small(F(2))
    return k+a/d,k+b/c

def entropy(prob):
    assert sum(prob)==1
    return tuple(-sum(x*log2_bounds(x)[i] for x in prob if x) for i in (1,0))

def distribution(p,tilt):
    # Anchor groups 0 and 4. Every other case is a within-half permutation.
    raw={}
    mass=Counter()
    for word in product((0,1),repeat=8):
        d=sum(word[:4])-sum(word[4:])
        if abs(d)>1:continue
        w=sum(word)-word[0]-word[4]
        prob=p**w*(1-p)**(6-w)/4
        raw[word]=(d,prob)
        mass[d]+=prob
    assert len(raw)==182 and mass[1]==mass[-1]
    result={x:prob/(mass[d]*(4 if d else 2) if tilt else sum(mass.values())) for x,(d,prob) in raw.items()}
    assert sum(result.values())==1
    marg=[sum(prob*x[i] for x,prob in result.items()) for i in range(8)]
    assert len(set(marg[1:4]+marg[5:]))==1
    signed=[sum(result[x] for x,(s,_) in raw.items() if s==d) for d in (-1,0,1)]
    assert min(signed)>F(1,5) and sum(x*x for x in signed)<F(2,5)
    if tilt:assert signed==[F(1,4),F(1,2),F(1,4)]
    return marg[1],entropy(result.values())[0],signed

def dims():
    for b in (0,1):
        for r in range(max(b,1),8+b):
            for c in range(max(b,r-4),min(r,3+b)+1):
                for e in range(max(b,c-2),min(c,1+b)+1):
                    yield b,r,c,e

def fibre(b,r,c,e,h,z):
    anchors=max(F(r,4),F(c,2),F(e))
    if b:
        anchors=max(anchors,F(5,4) if r>=2 else 1,[0,1,F(3,2),F(7,4),2][c])
    cost=(8-r)*h+(2-anchors)*(1-h)
    if c==4:cost=min(cost,(8-r)*(h/2+z))
    return cost

def prove(p,z,h,E,t,tilt):
    p,z,h,E,t=map(F,(p,z,h,E,t))
    q,lawentropy,signed=distribution(p,tilt)
    H=entropy([z,1-z])[1]
    assert q<z and H<h and lawentropy>E
    assert 2+6*h<=16*t and 4*t<1 and 3*t<1
    assert 1+6*h-11*t<t
    gaps={}
    for b,r,c,e in dims():
        C=fibre(b,r,c,e,h,z)
        gap=E-C-b-t*(r+c+e-3*b)
        if b:
            assert F(2,5)**10<F(1,2)**13
            gap=max(gap,F(3,10)-t*(r+c+e-3))
        assert gap>0,(b,r,c,e,gap)
        gaps[b,r,c,e]=gap
    print('model','balanced' if tilt else 'natural','t',float(t),'p',float(p))
    print('rare marginal %.12f < %.7f   H(cap) %.12f < %.7f'%(float(q),float(z),float(H),float(h)))
    print('entropy %.12f > %.7f   ternary law'% (float(lawentropy),float(E)),[round(float(x),10) for x in signed])
    for b in (0,1):
        block=[(v,k[1:]) for k,v in gaps.items() if k[0]==b]
        gap,rce=min(block)
        print('b',b,'classes',len(block),'min gap',gap,'=',float(gap),'at',rce)
    print('root gaps',float(1-4*t),float(12*t-1-6*h),'box gap',float(1-3*t))
    return min(gaps.values())

def colors():
    for u in product(range(4),repeat=4):
        assert sum(a!=b for a in u[:2] for b in u[2:])>=[0,0,2,3,4][len(set(u))]
    for i,j in product(range(5),repeat=2):
        if 0<i+j<8:assert i*(4-j)+j*(4-i)>=4

if __name__=='__main__':
    colors()
    prove('.053','.04212','.252','3.4148','.2195',False)
    prove('.0546','.04276','.2549','3.4273','.2206',True)
    prove('.059','.0464','.271','3.5154','.2267',True)
