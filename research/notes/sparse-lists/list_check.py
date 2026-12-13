"""Finite construction of the eight sparse lists and independent exhaustive checks.
Small trials choose prime sizes from actual list cardinalities. They do not model
asymptotic rates. No third-party packages. Use --full for larger instances.
"""
from itertools import product,combinations
from random import Random
from math import isqrt, comb
from collections import defaultdict
import sys
if not __debug__:raise SystemExit('assertions needed')

def roles(n):
    anchors=[[] for _ in range(8)]
    for i in range(n):
        anchors[i%4].append(i)
        anchors[4+(i+i//4)%4].append(i)
    return [(g,other) for g in anchors for other in [[i for i in range(n) if i not in g]]]

def count(n,k):return sum(comb(n,i) for i in range(k+1))
def masks(indices,k):
    for d in range(k+1):
        for v in combinations(indices,d):
            yield sum(1<<j for j in v)
def value(w,m):
    v=0
    while m:
        u=m&-m;v+=w[u.bit_length()-1];m^=u
    return v
def leaves(w,z):
    pairs=[]
    for j,((A,B),k) in enumerate(zip(roles(len(w)),z)):
        D=count(len(B),k)
        l=min(len(A), (len(A)+D.bit_length())//2)
        sign=1 if j<4 else -1
        L=[(sign*value(w,m), (m,)) for m in masks(A[:l],l)]
        R=[(sign*value(w,m|e),(m|e,)) for m in masks(A[l:],len(A)-l) for e in masks(B,k)]
        pairs.extend([L,R])
    return pairs

def labels(p,j,rng):
    a=[rng.randrange(p) for _ in range(j-1)]
    return a+[(-sum(a))%p]
def check(w,X):
    d=[sum((1 if j<4 else -1)*((m>>i)&1) for j,m in enumerate(X)) for i in range(len(w))]
    if not any(d) or max(map(abs,d))>1:return None
    A=tuple(i for i,v in enumerate(d) if v==1)
    B=tuple(i for i,v in enumerate(d) if v==-1)
    assert A and B and set(A).isdisjoint(B)
    assert sum(w[i] for i in A)==sum(w[i] for i in B)
    return A,B
class Limit(Exception):pass

def tree(w,z,ps,labs,limit=500000,allhits=False):
    L=leaves(w,z)
    peak=max(map(len,L))
    for lev,(p,lab) in enumerate(zip(ps,labs)):
        Q=[]
        for j,t in enumerate(lab):
            by=defaultdict(list)
            for x,X in L[2*j]:by[x%p].append((x,X))
            out=[]
            for y,Y in L[2*j+1]:
                for x,X in by.get((t-y)%p,()):
                    rec=(X[0]|Y[0],) if not lev else X+Y
                    out.append((x+y,rec))
                    if len(out)>limit:raise Limit()
            Q.append(out)
            peak=max(peak,len(out))
        L=Q
    by=defaultdict(list)
    for x,X in L[0]:by[x].append(X)
    hit=set()
    nmatch=0
    for y,Y in L[1]:
        for X in by.get(-y,()):
            nmatch+=1
            if nmatch>limit:raise Limit()
            v=X+Y
            if allhits:hit.add(v)
            else:
                pair=check(w,v)
                if pair:return pair,peak,nmatch
    if allhits:assert nmatch==len(hit)
    return hit if allhits else None,peak,nmatch

def direct(w,z,ps,labs):
    n=len(w)
    lists=[]
    for j,((A,B),k) in enumerate(zip(roles(n),z)):
        lists.append([m for m in range(1<<n) if sum((m>>i)&1 for i in B)<=k])
    found=set()
    for X in product(*lists):
        v=[sum((1 if j<4 else -1)*a for i,a in enumerate(w) if (m>>i)&1) for j,m in enumerate(X)]
        if sum(v):continue
        for p,lab in zip(ps,labs):
            if [x%p for x in v]!=lab:break
            v=[a+b for a,b in zip(v[::2],v[1::2])]
        else:found.add(X)
    nraw=1
    for row in lists:nraw*=len(row)
    return found,nraw

def compare():
    gen=Random(31121)
    nraw=nmatch=good=cases=0
    for w in [[1,1,1],[1,2,3],[2,4,5,7],[1,2,4,7],[1,2,3,5,9]]:
        for selected in [(0,1),(3,6)]:
            z=[int(j in selected) for j in range(8)]
            for ps in [(1,1,1),(1,2,1),(2,1,3),(3,5,7)]:
                labs=[labels(p,j,gen) for p,j in zip(ps,(8,4,2))]
                result,_,n=tree(w,z,ps,labs,allhits=True)
                brute,count0=direct(w,z,ps,labs)
                assert result==brute
                good+=sum(check(w,X)!=None for X in result)
                cases+=1;nraw+=count0;nmatch+=n
    print('Exact checks',cases,'raw assignments',nraw,'root matches',nmatch,'valid nonzero',good,flush=True)
    assert good>0 and nmatch>good
def prime(x):
    p=max(x|1,3)
    while any(p%v==0 for v in range(3,isqrt(p)+1,2)):p+=2
    return p
def run():
    rng=Random(31519)
    for n,trials in [(16,15),(24,15),(32,15),(40,15),(48,10),(56,10),(64,8)]:
        k=max(1,round(.04212*(3*n//4)))
        z=[k]*8
        scale=isqrt((1<<(n//4))*count(3*n//4,k))
        a=prime(scale)
        b=prime(a+2)
        ps=(a,b,prime(b+2))
        for kind in ['ordered','iid','specific']:
            ok=peak=nc=0
            for _ in range(trials):
                if kind=='ordered':
                    cuts=set()
                    while len(cuts)<n:cuts.add(rng.randrange(1,(1<<n)-1))
                    pts=[0]+sorted(cuts)
                    w=[y-x for x,y in zip(pts,pts[1:])]
                elif kind=='iid':
                    w=[rng.randint(1,((1<<n)-2)//n) for i in range(n)]
                else:
                    w=[1<<i for i in range(n-1)]+[(1<<(n-1))-(1<<(n-(n+4)//5))]
                assert len(w)==n and sum(w)<(1<<n)-1
                labs=[labels(p,j,rng) for p,j in zip(ps,(8,4,2))]
                try:
                    pair,peak1,examined=tree(w,z,ps,labs,limit=10*max(ps))
                except Limit:
                    nc+=1
                    continue
                peak=max(peak,peak1)
                ok+=pair is not None
            print('n',n,'k',k,'P',ps,kind,'first trial',str(ok)+'/'+str(trials),'aborts',nc,'peak',peak,flush=True)
if __name__=='__main__':
    compare()
    if '--full' in sys.argv:run()
