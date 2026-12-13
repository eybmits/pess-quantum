"""Uniform legal ordered PESS inputs by n distinct cuts, plus exact finite tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random
from experiment import groups, configuration, tree, Capped

if not __debug__:raise SystemExit('Run without -O')

def spacings(cuts,M):
    points=[0]+sorted(cuts)+[M]
    return [b-a for a,b in zip(points,points[1:])]

def uniform_input(n,rng):
    # Rejection works with arbitrarily large ranges, including n=64.
    M=(1<<n)-1
    cuts=set()
    while len(cuts)<n:cuts.add(rng.randrange(1,M))
    return spacings(cuts,M)[:-1]

def exact():
    for n,U in [(3,2),(4,2),(5,3)]:
        M=(1<<n)-1
        masses=Counter()
        boxes=Counter()
        boundary=0
        for cuts in combinations(range(1,M),n):
            v=spacings(cuts,M)
            assert all(x>0 for x in v) and sum(v)==M
            w=v[:-1]
            assert sum(w)<M
            p=F(n+1,M)
            masses[p**(n+1)*(1-p)**sum(x-1 for x in v)]+=1
            base=tuple((a-1)//U for a in w)
            if sum((a+1)*U for a in base)<M:boxes[base]+=1
            else:
                assert v[-1]<=n*U
                boundary+=1
        N=comb(M-1,n)
        assert len(masses)==1 and sum(masses.values())==N
        assert all(z==U**n for z in boxes.values())
        assert len(boxes)*U**n+boundary==N
        assert boundary*(M-1)<=N*n*n*U
        print('Uniform legal tuples',n,'total',N,'full boxes',len(boxes),'boundary points',boundary)

def run():
    rng=Random(226713)
    for n,wide,trials in [(24,7,25),(32,8,20),(40,12,16),(48,13,16),(56,16,10),(64,17,6)]:
        G=groups(n,wide)
        ok=aborts=peak=0
        for _ in range(trials):
            w=uniform_input(n,rng)
            assert len(w)==n and min(w)>0 and sum(w)<(1<<n)-1
            ps,labels=configuration(n,wide,rng)
            try:
                hits,good,size,pair,_=tree(w,G,ps,labels,cap=20*max(ps))
            except Capped:
                aborts+=1;continue
            if pair is not None:
                A,B=pair
                assert A!=B and sum(w[i] for i in A)==sum(w[i] for i in B)
                ok+=1
            peak=max(size,peak)
        print('Uniform legal n',n,'success',str(ok)+'/'+str(trials),'aborts',aborts,'peak list',peak,flush=True)

if __name__=='__main__':
    exact()
    run()
