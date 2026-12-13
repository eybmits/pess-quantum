"""Finite tests of Section 11C. All costs in the text are asymptotic.
Exhaustive enumeration here replaces, and does not simulate, the quantum search.
"""
from collections import Counter
from itertools import combinations
from random import Random
if not __debug__:
    raise SystemExit('Run with assertions enabled.')

def lowbit(x):return x&(-x)
def find_core(a,mode):
    if mode=='scale':
        sel=[]
        total=0
        for i in sorted(range(len(a)),key=lambda i:a[i]):
            if a[i]>total:
                sel.append(i)
                total+=a[i]
        return sel
    by={lowbit(v):i for i,v in enumerate(a)}
    return [by[v] for v in sorted(by)]

def inverse(a,sel,mode,target):
    # Return the original input mask on sel, or None on a miss.
    if target<0:return None
    mask=0
    for i in (sel[::-1] if mode=='scale' else sel):
        take=target>=a[i] if mode=='scale' else target&lowbit(a[i])
        if take:
            mask|=1<<i
            target-=a[i]
    return mask if target==0 else None

def sums(a,idx):
    pairs=[(0,0)]
    for i in idx:
        pairs.extend([(x+(1<<i),v+a[i]) for x,v in pairs])
    return pairs

def check(a,mode,q):
    sel=find_core(a,mode)
    if mode=='scale':
        for s in combinations(sorted(a),len(sel)+1):
            assert not all(v>sum(s[:i]) for i,v in enumerate(s))
    core=dict((v,x) for x,v in sums(a,sel))
    assert len(core)==2**len(sel)
    for t in range(sum(a)+2):
        assert inverse(a,sel,mode,t)==core.get(t)
    rest=sums(a,[i for i in range(len(a)) if i not in sel])
    freq=Counter(v%q for x,v in sums(a,range(len(a))))
    hits=0
    for x,v in sums(a,range(len(a))):
        for other,s in rest:
            for lift in range(sum(a)//q+1):
                inside=inverse(a,sel,mode,v%q+lift*q-s)
                if inside is not None and (inside|other)!=x:
                    hits+=1
    assert hits==sum(f*(f-1) for f in freq.values())
    assert hits>=2**len(a)-len(freq)
    return hits

def main():
    rng=Random(1393)
    cases=hits=0
    for n in range(3,10):
        for _ in range(10):
            a=sorted(rng.randint(1,2**n//n+1) for i in range(n))
            for mode in ('scale','valuation'):
                for q in (sum(a)+1,max(1,sum(a)//2+1)):
                    hits+=check(a,mode,q)
                    cases+=1
    print('Exhaustive core inversions and ordered-pair counts',cases,'cases,',hits,'hits')
    assert hits>0
    for n in (40,60,80,100,200,1000):
        ell=3*n//4
        a=[2**i for i in range(n)]
        b=2**(ell-6)
        D=2**(11*n//20)
        a[ell-6]=3*b
        a[ell]-=D
        a[-1]-=2*b-D+1
        assert max(len(find_core(a,k)) for k in ('scale','valuation'))>=n-3
    print('Six stress-test instances have a decodable block of at least n-3 weights')
if __name__=='__main__':main()
