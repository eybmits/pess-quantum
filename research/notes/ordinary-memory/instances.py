"""Finite exhaustive enumeration and planted tests of the list constructions.
Toy dimensions and moduli. These experiments do not estimate success rates.
"""
from collections import Counter,defaultdict
from itertools import product,combinations
from random import Random
from math import comb
from fractions import Fraction as F

if not __debug__:raise SystemExit('Run with assertions.')
bits=(0,1)
signs=(-1,0,1)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def binary(x):return min(x)>=0 and max(x)<=1
def support(x):return sum(i!=0 for i in x)
def dot(a,x):return sum(i*j for i,j in zip(a,x))
def flip(x,I):return tuple(v^int(i in I) for i,v in enumerate(x))

def guard():
    tests=0
    for n in range(1,13):
        for d in range(n+1):
            # Weight sum from the coefficient identity in the guard.
            value=sum(comb(n,k)*(2**k)*comb(n-k,d-k//2)
                    for k in range(0,n+1,2) if 0<=d-k//2<=n-k)
            assert value==comb(2*n,2*d)
            tests+=1
    print('Guard coefficient checks',tests)
    for n in range(1,8):
        for k in range(n+1):
            for d in range(n+1):
                for i in range(k+1):
                    a=d-i;b=d-(k-i)
                    if min(a,b)<0 or max(a,b)>n-k:continue
                    mid=(a+b)//2
                    assert comb(n-k,a)*comb(n-k,b)<=comb(n-k,mid)*comb(n-k,a+b-mid)
    print('Guard midpoint inequality passed through length 7')

def masks():
    b=list(product(bits,repeat=4))
    t=[x for x in product(signs,repeat=4) if support(x)==2]
    outer=[x+v for x,v in product(b,t)]
    # Inner binary block uses two halves. Each half has one flipped bit.
    # Signed block has 2 nonzeros. Send one to each child and cancel at 1 zero.
    bl=list(product(bits,repeat=2))
    ts=[x for x in product(signs,repeat=2) if support(x)==1]
    left=[x+y+z for x,y,z in product(bl,ts,t)]
    right=[x+y+z for x,y,z in product(ts,bl,t)]
    return outer,left,right

def generate(x):
    for I,J in product(combinations(range(4),2),repeat=2):
        v=flip(x[:4],I);z=flip(x[4:],J)
        yield v+sub(x[4:],z),z+sub(x[:4],v)

def expand(v):
    a,b,w=v[:2],v[2:4],v[4:]
    for i,j,k,t in product(range(2),range(2),
                          [k for k,y in enumerate(w) if y],
                          [k for k,y in enumerate(w) if not y]):
        p=flip(a,(i,));q=flip(b,(j,))
        h=tuple(y if l==k else int(l==t) for l,y in enumerate(w))
        yield p+sub(b,q)+h,sub(a,p)+q+sub(w,h)

def sum_match(v,z):return add(v,z[4:]+z[:4])
def validate(a,b):
    v=add(a,b)
    if not binary(v[:4]) or max(map(abs,v[4:]))>1 or support(v[4:])!=2:return False
    return sum((x,y)==(1,-1) for x,y in zip(a[4:],b[4:]))==1

def relation():
    outer,L,R=masks()
    raw={(v,z) for v,z in product(outer,repeat=2) if binary(sum_match(v,z))}
    rep={(v,z) for x in product(bits,repeat=8) for v,z in generate(x)}
    assert len(raw)==256*36 and raw==rep
    allin={(a,b) for a,b in product(L,R) if validate(a,b)}
    assert len(allin)==384*16 and allin=={e for v in outer for e in expand(v)}
    for fn,dom in [(generate,product(bits,repeat=8)),(expand,outer)]:
        for x in dom:
            w=list(fn(x))
            # Every pair of first components differs by a ternary word.
            assert len(set(a for a,b in w))==len(w)
            assert all(max(v)-min(v)<=1 for v in zip(*(a for a,b in w)))
    print('Outer pairs',len(outer)**2,'valid',len(raw),'inner pairs',len(L)*len(R),'valid',len(allin))
    # For equal-sum groups of corrections, completions to full sign strings.
    a=(1,2,3,7,9,10,12,17)
    by=defaultdict(list)
    for z in outer:by[dot(a,z)].append(z)
    oversized=0
    for vs in by.values():
        for v,w in combinations(vs,2):
            c=[u for u in product((-1,1),repeat=4) if all(
                (x==0 or x==r) and (y==0 or y==r) for x,y,r in zip(v[4:],w[4:],u))]
            assert bool(c)==(max(map(abs,sub(v,w)))==1)
        if len(vs)>4:
            oversized+=1
            assert any(max(map(abs,sub(x,y)))==1 for x,y in combinations(vs[:5],2))
    assert oversized>0
    print('Oversized equal-sum groups',oversized)

def merged(a,L,R,alpha,beta,tag,target):
    # The prefix modulus 5 divides the outer modulus 35.
    lookup=defaultdict(list)
    for x in L:
        g=dot(a,x)
        if g%5==beta:lookup[g%35,dot(tag,x)%3].append(x)
    out=set()
    for y in R:
        g=dot(a,y)
        for x in lookup[(alpha-g)%35,(target-dot(tag,y))%3]:
            if validate(x,y):out.add(add(x,y))
    return out

def trials():
    rng=Random(43115)
    a=(1,2,3,7,11,13,17,29)
    ar=a[4:]+a[:4]
    outer,L,R=masks()
    allx=list(product(bits,repeat=8))
    by=defaultdict(list)
    for x in allx:by[dot(a,x)].append(x)
    pairs=[p for xs in by.values() for p in combinations(xs,2)]
    def one(weight,v):
        tag=tuple(rng.randrange(3) for _ in range(8))
        alpha=dot(weight,v)%35;beta=dot(weight,rng.choice(list(expand(v)))[0])%5
        target=dot(tag,v)%3
        got=merged(weight,L,R,alpha,beta,tag,target)
        expected={t for t in outer if dot(weight,t)%35==alpha and dot(tag,t)%3==target
                    and any(dot(weight,x)%5==beta for x,y in expand(t))}
        assert v in got and got==expected
        return got
    hits=0
    for _ in range(100):
        x,y=rng.choice(pairs)
        gamma=dot(a,x)%385
        sols=[]
        for mask in (x,y):
            v,z=rng.choice(list(generate(mask)))
            A=one(a,v);B=one(ar,z)
            assert (dot(a,v)+dot(ar,z))%385==gamma
            byres=defaultdict(list)
            for u in A:byres[dot(a,u)%385].append(u)
            out=set()
            for v0 in B:
                for u0 in byres[(gamma-dot(ar,v0))%385]:
                    w=sum_match(u0,v0)
                    if binary(w):out.add(w)
            assert out=={sum_match(i,j) for i,j in product(A,B)
                       if (dot(a,i)+dot(ar,j))%385==gamma and binary(sum_match(i,j))}
            assert mask in out
            hits+=len(out)
            sols.append(out)
        assert any(i!=j and dot(a,i)==dot(a,j) for i,j in product(*sols))
    print('Planted two-witness searches 100, inner comparisons 400, returned masks',hits)

def thinning():
    # One affine component over F3 takes equal inputs to identical labels.
    # Each pair of different vectors has independent outputs.
    vectors=list(product(signs,repeat=3))
    for v,w in product(vectors,repeat=2):
        n=sum((dot(v,a)+b)%3==0 and (dot(w,a)+b)%3==0
                for a in vectors for b in range(3))
        assert F(n,81)==(F(1,3) if v==w else F(1,9))
    print('Pairwise hashing comparisons',len(vectors)**2)
    # Compatible completions for an outer half, with type-preserving counts.
    outer,_,_=masks()
    deg=[sum(binary(sum_match(v,z)) for z in outer) for v in outer]
    assert set(deg)=={comb(4,2)*2**(4-2)}
    print('Fixed-component completions',deg[0],'for each of',len(deg),'components')
    # Nonparallel distinct differences of 3 separate binary inputs.
    total=0
    for a,b,c in combinations(product(bits,repeat=5),3):
        v,w=sub(a,b),sub(a,c)
        assert any(abs(v[i]*w[j]-v[j]*w[i])==1 for i,j in combinations(range(5),2))
        total+=1
    print('Independence checks on triples for value splitting',total)

if __name__=='__main__':
    guard()
    relation()
    trials()
    thinning()
