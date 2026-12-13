"""Section 11B. Exact integer counts, interval sweeps and rational energy bounds.
The last check uses the two elementary sine estimates proved in the note.
"""
from fractions import Fraction as F
from collections import Counter
if not __debug__:
    raise SystemExit('Run with assertions enabled.')

def inputs(n, ell, delta):
    M=2**ell
    b=M//64
    q=M-delta
    assert 0<delta<b and n>=ell+3
    a=[2**i for i in range(n)]
    a[ell-6]=3*b
    a[ell]=q
    a[-1]-=2*b-delta+1
    a.sort()
    assert a[0]>0 and sum(a)==2**n-2
    distance=sum(abs(v-2**i) for i,v in enumerate(a))
    assert distance==4*b+1 and 8*distance<=M<16*distance
    assert sum(a[:ell])>M-1 and a[ell]==q
    return a[:ell],q,b

def small():
    tested=0
    for ell in range(8,18):
        for delta in sorted({1,2**(ell-7),2**(ell-6)-1}):
            a,q,b=inputs(ell+4,ell,delta)
            sums=[0]
            for w in a:
                sums.extend([x+w for x in sums])
            hist=Counter(s%q for s in sums)
            for x in range(q):
                E=(x<delta)-(b<=x<b+delta)+(2*b<=x<2*b+delta)
                assert hist[x]==1+E
            assert len(sums)-len(hist)==2*delta
            tested+=1
    print('Exhaustive prefix histograms',tested)

def sweep(n):
    ell=3*n//4
    delta=2**(11*n//20)
    a,q,b=inputs(n,ell,delta)
    # First ell-6 powers give all residues in [0,b) once.
    assert a[:-6]==[2**i for i in range(ell-6)]
    starts=[0]
    for w in a[-6:]:
        starts.extend([x+w for x in starts])
    assert len(starts)==64
    def add_interval(table,start,stop,wt):
        table[start]+=wt
        table[stop]-=wt
    changes=Counter()
    for s in starts:
        s%=q
        add_interval(changes,s,min(q,s+b),1)
        if s+b>q:
            add_interval(changes,0,s+b-q,1)
    add_interval(changes,0,q,-1)
    for start,wt in ((0,1),(b,-1),(2*b,1)):
        add_interval(changes,start,start+delta,-wt)
    assert all(c==0 for c in changes.values())
    if n>=80:
        # Band size for |j| <= q/(2D). Sum of |1-z^b+z^(2b)|^2
        # on it is at least 3B - 160 by two geometric series.
        B=2*(q//(2*delta))+1
        assert B==q//delta and B*delta==q
        # |sum z^k| >= D/2. For every cap in Sec. 11A, cap^2 <= 3D 2^(n/2).
        tail=F(3*B-160,4)*delta**2 - B*3*delta*2**(n//2)
        frac=tail/(q*3*delta)
        assert frac>F(1,16)
        print('n',n,'certified energy fraction above cap >',int(frac*10000)/10000)
    else:
        print('n',n,'prefix excess formula verified')
if __name__=='__main__':
    small()
    for n in (40,60,80,100,120,160,200,400,1000):
        sweep(n)
