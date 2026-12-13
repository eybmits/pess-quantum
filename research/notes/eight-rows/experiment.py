"""Small implementation of the classical four-level construction.

Finite instances use nearby primes for the bucket sizes and the nearest
feasible counts. This tests the algorithm, not the proof's asymptotic
support sizes. Python 3.9+, no dependencies. Use --full for larger tests.
"""
from collections import defaultdict, Counter
from math import isqrt, ceil, log2
from random import Random
from itertools import product
import sys
if not __debug__:
    raise SystemExit("Run without -O")

def groups(n,wide):
    g=[list(range(wide)) for _ in range(8)]
    # Narrow positions choose one group in each half. Both marginals stay
    # balanced. Complete runs of 16 narrow positions cover all pair types.
    for i in range(wide,n):
        j=i-wide
        g[j%4].append(i)
        g[4+(j+j//4)%4].append(i)
    return g

def nextprime(n):
    m=max(3,n|1)
    while any(m%j==0 for j in range(3,isqrt(m)+1,2)):m+=2
    return m

def configuration(n,wide,rng):
    # All proof moduli are within constant factors of 2**(t*n).
    start=round(2**((2*n+6*wide)/16))
    ps=[]
    for _ in range(3):
        q=nextprime(start)
        ps.append(q)
        start=q+2
    return ps,random_labels(ps,rng)

def random_labels(ps,rng):
    ans=[]
    for p,r in zip(ps,(8,4,2)):
        a=[rng.randrange(p) for _ in range(r-1)]
        a.append((-sum(a))%p)
        ans.append(a)
    return ans

def subsets(w,iblock,g):
    # An assignment is an 8*n bit unsigned word.
    n=len(w)
    entries=[(0,0)]
    for i in iblock:
        d=1<<(g*n+i)
        s=w[i] if g<4 else -w[i]
        entries += [(x+s,y|d) for x,y in entries]
    return entries

def collision(w,word):
    n=len(w)
    diff=[sum((1 if j<4 else -1)*((word>>(n*j+i))&1) for j in range(8))
          for i in range(n)]
    if not any(diff) or max(map(abs,diff))>1:return None
    left=tuple(i for i,e in enumerate(diff) if e==1)
    right=tuple(i for i,e in enumerate(diff) if e==-1)
    assert left!=right
    assert sum(w[i] for i in left)==sum(w[i] for i in right)
    return left,right

class Capped(Exception):
    pass

def tree(w,G,ps,labels,cap=1000000,record=False):
    # Materialise every surviving assignment. Equal sums with different
    # representations must remain distinct until validity is checked.
    L=[]
    for j,I in enumerate(G):
        k=len(I)//2
        L.extend([subsets(w,I[:k],j),subsets(w,I[k:],j)])
    peak=max(map(len,L))
    for p,targets in zip(ps,labels):
        new=[]
        for j,s in enumerate(targets):
            lookup=defaultdict(list)
            for a,x in L[2*j]:
                lookup[a%p].append((a,x))
            out=[]
            for b,y in L[2*j+1]:
                for a,x in lookup.get((s-b)%p,()):
                    out.append((a+b,x|y))
                    if len(out)>cap:raise Capped
            peak=max(peak,len(out))
            new.append(out)
        L=new
    left=defaultdict(list)
    for a,x in L[0]:left[a].append(x)
    hits=0;good=0;example=None
    allmatches=set()
    for b,y in L[1]:
        for x in left.get(-b,()):
            hits+=1
            if hits>cap:raise Capped
            if record:allmatches.add(x|y)
            pair=collision(w,x|y)
            if pair is not None:
                good+=1
                if example is None:example=pair
                if not record:return hits,good,peak,example,None
    return hits,good,peak,example,allmatches

def brute(w,G,ps,labels):
    # Start from all raw assignments, with no pruning or precomputed lists.
    n=len(w)
    slots=[(j,i) for j,I in enumerate(G) for i in I]
    matches=set()
    for bits in range(1<<len(slots)):
        totals=[0]*8
        word=0
        for k,(g,i) in enumerate(slots):
            if bits>>k&1:
                totals[g]+=w[i] if g<4 else -w[i]
                word|=1<<(n*g+i)
        if sum(totals):continue
        for p,lab in zip(ps,labels):
            if any(x%p!=a for x,a in zip(totals,lab)):break
            totals=[a+b for a,b in zip(totals[::2],totals[1::2])]
        else:matches.add(word)
    return matches

def check_small():
    rng=Random(261212)
    count=0;raw=0;matches=0;valid=0
    for w,wide in [([1,1,1,1,1],1),([1,2,3,4,5],1),([2,4,8,7,9],1),
                    ([1,1,1],2),([1,2,3],2),([3,5,8,1,9,2,4,6],0)]:
        G=groups(len(w),wide)
        for ps in ((1,1,1),(2,1,1),(1,3,2),(2,3,5)):
            lab=random_labels(ps,rng)
            if ps==(2,3,5):lab=[[0]*s for s in (8,4,2)]
            hits,good,peak,pair,words=tree(w,G,ps,lab,record=True)
            correct=brute(w,G,ps,lab)
            assert words==correct and len(words)==hits
            valid2=sum(collision(w,x) is not None for x in correct)
            assert valid2==good
            raw+=1<<sum(map(len,G))
            count+=1;matches+=hits;valid+=good
    print('Brute comparisons',count,'raw assignments',raw,'root matches',matches,'valid',valid)
    assert valid>0 and matches>valid

def run_tests(full=False):
    rng=Random(122026)
    cases=[(24,7,25),(32,8,20),(40,12,16)]
    if full:cases.extend([(48,13,16),(56,16,10),(64,17,6)])
    for n,wide,trials in cases:
        G=groups(n,wide)
        bound=((1<<n)-2)//n
        for kind in ('random','near','far'):
            success=aborts=peaks=examined=0
            for _ in range(trials):
                if kind=='random':
                    w=[rng.randint(1,bound) for _ in range(n)]
                elif kind=='near':
                    # Binary list with its last digit one smaller. The unique
                    # collision reaches the top bit. Leave the input ordered.
                    w=[1<<i for i in range(n)]
                    w[-1]-=1
                else:
                    # One signed relation of support three, with 2**(n-3) lifts.
                    w=[1<<i for i in range(n)]
                    w[-1]=3*(1<<(n-3))
                assert sum(w)<2**n-1
                ps,lab=configuration(n,wide,rng)
                try:
                    hits,good,peak,pair,_=tree(w,G,ps,lab,cap=20*max(ps))
                except Capped:
                    aborts+=1;continue
                peaks=max(peaks,peak);examined+=hits
                success+=int(pair is not None)
            print('n',n,'wide',wide,kind,'first trial successes',str(success)+'/'+str(trials),
                  'capped',aborts,'peak list',peaks,'matches examined',examined,flush=True)
if __name__=='__main__':
    check_small()
    run_tests('--full' in sys.argv)
