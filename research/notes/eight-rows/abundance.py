"""Numerical certificate and finite checks for the many-pair extension.
Standard Python 3.9 or later, without -O. No third-party dependencies.
"""
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from itertools import product,combinations
from math import comb
from random import Random
from short import filtered,prime

if not __debug__:raise SystemExit('Run without -O')

# The atanh series has argument at most 1/3 on [1,2].
# Include terms through degree 23 and bound the whole positive tail.
@lru_cache(None)
def ln(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    lo=2*sum(z**j/j for j in range(1,25,2))
    return lo,lo+2*z**25/(25*(1-z*z))

def lg(x):
    assert isinstance(x,F) and x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<F(2)**k:k-=1
    a,b=ln(x/F(2)**k)
    c,d=ln(F(2))
    return k+a/d,k+b/c

@lru_cache(None)
def entropy(x):
    assert 0<x<F(1,2)
    a,b=lg(x);c,d=lg(1-x)
    return -x*b-(1-x)*d,-x*a-(1-x)*c

def bounds():
    alpha=F('.188')
    tau=F('.001')
    rates=[]
    for i in range(304,600):
        l=F(i,2000);u=F(i+1,2000)
        x=l/2+alpha*l*l;X=u/2+alpha*u*u
        assert X<F('.167') and X/2<F('.152')
        low=l-tau+(1-u)*entropy(alpha*l*l/(1-l))[0]
        high=u-tau+(1-l)*entropy(alpha*u*u/(1-u))[1]
        z=entropy(X/2)[1]
        assert low-X>0
        assert 2*X*(1-X)<l-F('.0037')
        rates.append((X,high-x,z-x,2*z-x-low))
    top=[max(a) for a in zip(*rates)]
    for v,b in zip(top,['.16692','.247452','.247642','.249364']):assert v<=F(b)
    print('Exact intervals',len(rates),'upper bounds',' '.join('%.10f'%float(a) for a in top))

def finite_check(w,k,h):
    n=len(w)
    sums=[sum(x for i,x in enumerate(w) if y>>i&1) for y in range(2**n)]
    pairs=[(a,b) for a,b in combinations(range(2**n),2)
           if sums[a]==sums[b] and bin(a^b).count('1')==k]
    chosen={}
    for a,b in pairs:chosen.setdefault(sums[a],(a,b))
    assert pairs and len(pairs)%(2**(n-k))==0
    q=k//2+h
    q1=(k+1)//2+h
    R=comb(n-k,h)
    D=len(pairs)//(2**(n-k))
    assert k%2==0 or q1==q+1
    sign_count=comb(k,k//2)*(1+(k%2))
    def total(ps):
        vals=[]
        for mask in range(2**n):
            live=[(a,b) for a,b in ps
                  if sorted((bin(a^mask).count('1'),bin(b^mask).count('1')))==[q,q1]]
            if ps is not pairs:
                assert len(set(sums[a] for a,b in live))==len(live)
            vals.append(len(live))
        assert sum(vals)==sign_count*R*len(ps)
        assert max(vals)<=D*R
        return max(vals)
    peak=total(pairs);total(list(chosen.values()))
    print('Full sign scan n',n,'k',k,'h',h,'pairs',len(pairs),'sums',len(chosen),
          'directions',D,'maximum surviving pairs',peak)

def trials():
    rng=Random(52914)
    # A finite fixture with many different relations. Use a small prime
    # scale instead of exponential rounding to keep the fixtures small.
    n=21;k=6;h=1
    w=[1+4*i for i in range(n)]
    R=comb(n-k,h)
    S=2**(k//2+h)
    T=(2**k*R+S-1)//S
    hits=0
    for _ in range(300):
        a=[x*rng.choice([-1,1]) for x in w]
        p=prime(S,rng);t=prime(T,rng)
        j=rng.randrange(p*t)
        b1=rng.randrange(p);b2=rng.randrange(p)
        L=filtered(a,k//2+h,p,t,j,b1)
        R2=filtered(a,k//2+h,p,t,j,b2)
        neg=sum(1<<i for i,x in enumerate(a) if x<0)
        ok=False
        for x,A in L:
            for y,B in R2:
                if x!=y or A==B:continue
                ok=True
                assert sum(v for i,v in enumerate(w) if (A^neg)>>i&1)==sum(
                           v for i,v in enumerate(w) if (B^neg)>>i&1)
        hits+=ok
    print('Additional list checks, successes in 300 random trials',hits)
    assert hits>0

if __name__=='__main__':
    bounds()
    finite_check([1,2,3,4,5,6,7,8,9],4,1)
    finite_check([1,2,3,4,5,6,7,8,9],3,2)
    finite_check([1,2,4,8,16,32,64,96],3,1)
    trials()
