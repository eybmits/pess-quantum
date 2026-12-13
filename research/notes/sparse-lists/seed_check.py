"""Finite checks for the deterministic seed in Section 7G.
Enumeration and exact total variation at small scales only.
"""
from collections import Counter
from itertools import combinations,product
from math import comb,prod
from fractions import Fraction as F

def decode(r,mods,levels):
    result=[]
    for p,k in zip(mods,levels):
        row=[]
        for _ in range(k-1):
            r,t=divmod(r,p)
            row.append(t)
        row.append((-sum(row))%p)
        result.append(tuple(row))
    assert r==0
    return tuple(result)

def counts(weights,limit):
    # Number of nonnegative integer vectors in the weighted simplex.
    if limit<0:return 0
    v=[1]*(limit+1)
    for w in weights:
        for i in range(w,limit+1):v[i]+=v[i-w]
    return v[limit]

def example_seed():
    mods=(2,3,5);levels=(4,3,2)
    L=prod(p**(k-1) for p,k in zip(mods,levels))
    decoded=[decode(r,mods,levels) for r in range(L)]
    assert len(set(decoded))==L
    assert all(sum(x)%p==0 for y in decoded for x,p in zip(y,mods))
    for base in (4,5,7,9):
        n=base**5
        raw=Counter(i%L for i in range(n))
        tv=sum(abs(F(c,n)-F(1,L)) for c in raw.values())/2
        assert tv<=F(L,n)
    print('mixed-radix labels',L,'tuples verified')
    assert 5*999*100>498019
    print('seed exponent gap',F(5*999*100-498019,100000))

def simplex(w,b,N):
    total=counts(w,N)
    # Condition on each residue vector. Quotient coordinates remain a simplex.
    d=len(w)
    tab=[counts(w,i) for i in range(N//b+1)]
    vals=[]
    for v in product(range(b),repeat=d):
        left=N-sum(x*a for x,a in zip(v,w))
        vals.append(0 if left<0 else tab[left//b])
    assert sum(vals)==total
    tv=sum(abs(F(v,total)-F(1,b**d)) for v in vals)/2
    partial=1-F(counts(w,N-b*sum(w)),total)
    assert tv<=partial
    print('weighted simplex',w,'side',b,'slack',N,'TV %.6f'%float(tv),
          'boundary bound %.6f'%float(partial))

def sorted_cases():
    # m=2 retained. Check both conditional suffix descriptions directly.
    m=2;n=m+6;M=15;N=55
    iid=Counter();legal=Counter()
    for x in combinations(range(1,M+1),n):
        b=tuple(y-x0-1 for x0,y in zip(x[m-1:],x[m:]))
        assert x[-1]==x[m-1]+6+sum(b)
        assert sum(x[m:])==6*x[m-1]+21+sum((6-i)*t for i,t in enumerate(b))
        iid[x[:m+1]]+=1
    for v,count in iid.items():assert count==comb(M-v[-1],5)
    for x in combinations(range(1,N+1-n*(n-1)//2+1),n):
        if sum(x)<=N:legal[x[:m]]+=1
    for v,count in legal.items():
        R=N-sum(v)-6*v[-1]-21
        assert counts((6,5,4,3,2,1),R)==count
    print('sorted conditional counts',len(iid),len(legal))

if __name__=='__main__':
    example_seed()
    for w in [(1,)*5,(6,5,4,3,2,1)]:simplex(w,3,120)
    sorted_cases()
