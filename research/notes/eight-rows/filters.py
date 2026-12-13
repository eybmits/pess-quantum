"""Independent finite tests for some key steps of the probability arguments.
Only small instances and exact arithmetic. Requires Python 3.9 or later."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from random import Random
from math import gcd
from certificate import wide_law
from short import filtered, prime
if not __debug__:
    raise SystemExit('Run without -O')

def rank(rows):
    if not rows:return 0
    M=[list(map(F,row)) for row in rows]
    j=0
    for i in range(len(M[0])):
        p=next((k for k in range(j,len(M)) if M[k][i]),None)
        if p is None:continue
        M[j],M[p]=M[p],M[j]
        pivot=M[j][i]
        M[j]=[x/pivot for x in M[j]]
        for k in range(j+1,len(M)):
            if M[k][i]:
                M[k]=[x-M[k][i]*y for x,y in zip(M[k],M[j])]
        j+=1
        if j==len(M):break
    return j

def subspace_tests():
    rng=Random(2352267)
    levels={n:[tuple(int(i*n//8==j) for i in range(8)) for j in range(n)]
            for n in (1,2,4,8)}
    cases=0
    for _ in range(240):
        B=[]
        for n in (1,2,4,8):
            for j in range(rng.randrange(min(4,n)+1)):
                v=[rng.choice([-1,0,1]) for _ in range(n)]
                B.append(tuple(v[i*n//8] for i in range(8)))
        r=rank(B)
        if not r:continue
        dep=int(rank(B+levels[1])==r)
        c=r+4-rank(B+levels[4])
        e=r+2-rank(B+levels[2])
        # Exact computation of the two collision probabilities in Section 5.
        prod2=F(1)
        for i,j in product(range(4),range(4,8)):
            vals=Counter(tuple(row[i]*a+row[j]*b for row in B)
                         for a,b in product([0,1],repeat=2))
            prod2*=sum(F(x,4)**2 for x in vals.values())
        lo2=max(F(r,4),F(c,2),F(e))
        if dep:lo2=max(lo2,F(5,4) if r>=2 else F(1),[0,F(1),F(3,2),F(7,4),F(2)][c])
        assert prod2<=F(1,2)**int(16*lo2)
        for tilt in (False,True):
            law=wide_law(tilt)
            cp=sum(x*x for x in law.values())
            vals=Counter()
            for word,p in law.items():
                vals[tuple(sum(x*y for x,y in zip(row,word)) for row in B)]+=p
            out=sum(x*x for x in vals.values())
            assert out<=cp*(2**(8-r))
            if max(2*c,4*e)>r:
                assert out<=F(4,5)*cp*(2**(8-r))
            if c==4:assert (out/cp)**50<=2**(33*(8-r))
            if dep:assert out**10< F(1,2)**13
            cases+=1
    print('Exact projection checks',cases)

def box_tests():
    # Two independent exact equations with determinant 2. Solved pivots
    # are (x+y)/2 and (x-y)/2. Restricting the free variables to a parity
    # class must not affect congruence fractions for odd, coprime moduli.
    mods=(3,5,7)
    K=3*5*7
    counts=Counter()
    for x,y in product(range(-19,2*K-19),range(3,2*K+3)):
        u,v=x+y,x-y
        if u%2 or v%2:continue
        u//=2;v//=2
        key=(x%2,(u+2*v)%3,(x+u)%5,(y-v)%7)
        counts[key]+=1
    assert len(counts)==2*K
    assert set(counts.values())=={K}
    print('Exact CRT and parity classes',len(counts),'equal counts',K)

def random_short_tests():
    from math import comb
    rng=Random(425558)
    for n,k in [(12,2),(14,3),(16,4),(20,5),(14,2),(20,3),(27,4),(33,5)]:
        w=[2**i for i in range(n-1)]+[(1<<(n-1))-(1<<(n-k))]
        h=k//2 if 1000*k<=145*n else 11*k//20
        q=k//2+h
        R=comb(n-k,h)
        B=comb(q,q//2)
        successes=0
        # Labels chosen without knowing either side of the planted relation.
        for _ in range(400):
            S=prime(B,rng);T=prime((R+B-1)//B,rng)
            j=rng.randrange(S*T)
            a=[v*rng.choice([-1,1]) for v in w]
            left=filtered(a,k//2+h,S,T,j,rng.randrange(S))
            right=filtered(a,(k+1)//2+h,S,T,j,rng.randrange(S))
            negmask=sum(1<<i for i,x in enumerate(a) if x<0)
            hits=[(A^negmask,B2^negmask) for x,A in left for y,B2 in right if x==y and A!=B2]
            for A,B2 in hits:
                assert A!=B2 and bin(A^B2).count("1")==k
                assert sum(x for i,x in enumerate(w) if (A>>i)&1)==sum(x for i,x in enumerate(w) if (B2>>i)&1)
            successes+=bool(hits)
        print('Random labels, n',n,'support',k,'one trial successes',successes,'of 400',
              'inside cutoff' if k*1000<=152*n else 'mechanism only')
if __name__=='__main__':
    subspace_tests()
    box_tests()
    random_short_tests()
