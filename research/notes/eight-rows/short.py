"""Small exact checks for the short-relation method and its exponents.

Python 3.9+. No third-party dependencies. The fixtures use direct enumeration
for selecting the low-weight sublists instead of the asymptotic counting DP.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb,isqrt
from random import Random
from collections import defaultdict, Counter

if not __debug__:
    raise SystemExit("Run without -O")

def unit_ln(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    lo=2*sum(z**i/i for i in range(1,81,2))
    return lo,lo+2*z**81/(81*(1-z*z))

def lg(x):
    x=F(x)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<F(2)**k:k-=1
    a,b=unit_ln(x/F(2)**k)
    c,d=unit_ln(F(2))
    return k+a/d,k+b/c

def H(x):
    l,r=lg(x);u,v=lg(1-x)
    return -x*r-(1-x)*v,-x*l-(1-x)*u

def rates():
    for c,upper in [(F('.5'),F('.145')),(F('.55'),F('.152'))]:
        a=c+F('.5')
        h=a*upper
        r0,r1=(j*(1-upper) for j in H(c*upper/(1-upper)))
        z=H(h/2)[1]
        bounds=[h,r1-h,z-h,2*z-h-r0]
        print('Block end',float(upper),'rates',' '.join('%.10f'%float(x) for x in bounds))
        assert max(bounds)<F('.2495')
    w=F('.152')
    assert (1-F('1.55')*w)/(F('.55')*w)>8
    assert (1-F('1.55')*w)/(1-w)>F('.9')
    assert (2-F('1.05')*w)/F('1.05')>F('1.7')
    assert lg(F('.9'))[0]>-F('.2')
    assert lg(F('1.7'))[0]>F('.7')
    assert lg(1/w)[0]>F('2.5')
    assert lg(F('.5'))==(F(-1),F(-1))
    v=F('.145')
    assert F('1.1')*(1-F('.55')*v/(1-v))<1
    print('All endpoint and derivative bounds passed.')

def prime(q,rng):
    q=max(2,q)
    return rng.choice([p for p in range(q,2*q+1) if all(p%i for i in range(2,isqrt(p)+1))])

def parts(a,h):
    return [(sum(a[i] for i in sub),sum(1<<i for i in sub)) for sub in combinations(range(len(a)),h)]

def filtered(a,sz,S,T,j,b):
    # Return every distinct disjoint union matching the two levels.
    lookup=defaultdict(list)
    for x,I in parts(a,sz//2):
        if x%S==b:lookup[x%(S*T)].append((x,I))
    ret=set()
    for y,J in parts(a,sz-sz//2):
        if (j-y)%S!=b:continue
        for x,I in lookup.get((j-y)%(S*T),()):
            assert x%S==b and (x+y)%(S*T)==j
            if I&J==0:ret.add((x+y,I|J))
    return ret

def direct(a,sz,S,T,j,b):
    ans=set()
    for z,mask in parts(a,sz):
        if z%(S*T)!=j:continue
        I=[i for i in range(len(a)) if mask>>i&1]
        if any(sum(a[i] for i in sub)%S==b for sub in combinations(I,sz//2)):
            ans.add((z,mask))
    return ans

def check():
    rng=Random(226707)
    calls=hits=eligible=0
    for n,k in [(12,2),(14,3),(16,4),(20,5),(21,6)]:
        # A binary prefix and a sum of the top k-1 powers as the last term.
        # All collisions differ on exactly k bits.
        weights=[2**i for i in range(n-1)]+[(1<<(n-1))-(1<<(n-k))]
        assert sum(weights)<2**n-1
        h=k//2 if 1000*k<=145*n else 11*k//20
        q=k//2+h
        R=comb(n-k,h)
        B=comb(q,q//2)
        for _ in range(18):
            S=prime(B,rng);T=prime((R+B-1)//B,rng)
            signs=[rng.choice([-1,1]) for _ in range(n)]
            a=[w*s for w,s in zip(weights,signs)]
            pos=[i for i in range(n-k,n) if (1 if i<n-1 else -1)*signs[i]==1]
            neg=[i for i in range(n-k,n) if i not in pos]
            if abs(len(pos)-len(neg))>1:continue
            if len(pos)>len(neg):pos,neg=neg,pos
            extra=rng.sample(range(n-k),h)
            j=sum(a[i] for i in pos+extra)%(S*T)
            assert j==sum(a[i] for i in neg+extra)%(S*T)
            eligible+=1
            buckets=[]
            for side in [pos,neg]:
                sz=len(side)+h
                b=sum(a[i] for i in rng.sample(side+extra,sz//2))%S
                for choice in [b,rng.randrange(S)]:
                    result=filtered(a,sz,S,T,j,choice)
                    assert result==direct(a,sz,S,T,j,choice)
                    calls+=1
                chosen=filtered(a,sz,S,T,j,b)
                assert (sum(a[i] for i in side+extra),sum(1<<i for i in side+extra)) in chosen
                buckets.append(chosen)
            assert any(x==y and A!=B2 for x,A in buckets[0] for y,B2 in buckets[1])
            hits+=1
    print('Direct comparisons',calls,'planted label recoveries',hits,'of',eligible)
    assert hits==eligible and eligible>0

if __name__=='__main__':
    rates()
    check()
