"""Small exhaustive and seeded checks of the combinatorial reductions.
No QRACM or quantum simulation. Run with Python 3, no dependencies."""
from fractions import Fraction
from itertools import product, combinations, combinations_with_replacement
from collections import defaultdict, Counter
from math import comb, gcd
from random import Random
from bisect import bisect_left, bisect_right
if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")

rng=Random(621212)
def dots(w, x):
    return sum(a*i for a,i in zip(w,x))
def bitvec(n):
    return list(product((0,1), repeat=n))
def masks(n,d):
    return [tuple(int(i in a) for i in range(n)) for a in combinations(range(n),d)]
def sums(a):
    s=[0]
    for v in a:s+=[v+x for x in s]
    return s
def grouped(tuples):
    d=defaultdict(list)
    for k,v in tuples:d[k].append(v)
    return d

def reps_and_guard():
    total=bad=disjoint=0
    # In each block the first half consists of zeros and the other half of
    # ones. Choose fixed flip counts separately on the four classes of bits.
    # Small counts here exercise both signs, unlike rounding the exponents
    # down on these tiny inputs.
    for b,c,d,l,r in [(4,4,1,0,1),(4,6,1,1,2),(6,4,1,1,2),(6,6,1,1,2)]:
        shape=(b//2,b//2,c//2,c//2)
        flips=(d,d,l,r)
        n=b+c
        x=tuple(int(i%2==1) for i,size in enumerate(shape) for _ in range(size))
        rates=[Fraction(k,size) for k,size in zip(flips,shape) for _ in range(size)]
        R=comb(b//2,d)**2*comb(c//2,l)*comb(c//2,r)
        Y=comb(b,b//2)*comb(c,c//2+l-r)
        Z=comb(b,d)*comb(b-d,d)*comb(c,l)*comb(c-l,r)
        assert Y*Z>=comb(b,b//2)*comb(c,c//2)*R
        ys=[]
        for parts in product(*(masks(size,k) for k,size in zip(flips,shape))):
            mask=sum(parts,())
            y=tuple(a^z for a,z in zip(x,mask))
            z=tuple(a-v for a,v in zip(x,y))
            assert sum(y[:b])==b//2 and sum(y[b:])==c//2+l-r
            assert z[:b].count(1)==z[:b].count(-1)==d
            assert z[b:].count(1)==r and z[b:].count(-1)==l
            ys.append(y)
        assert len(ys)==len(set(ys))==R
        weights=[tuple([1]*n),tuple(1<<j for j in range(n)),tuple(2**(j//2) for j in range(n))]
        weights += [tuple(rng.randint(-60,60) for _ in range(n)) for _ in range(120)]
        for w in weights:
            buckets=grouped((dots(w,y),y) for y in ys)
            total+=1
            if len(buckets)*2>R:continue
            bad+=1
            edges=[]
            for group in buckets.values():
                for v,w2 in zip(group[::2],group[1::2]):
                    assert dots(w,v)==dots(w,w2) and v!=w2
                    edges.append(tuple(s-t for s,t in zip(v,w2)))
            assert len(edges)*4>=R
            disjoint+=len(edges)
            for J in [list(range(n)),list(range(0,n,2)),list(range(1,n,2))]:
                mu=Counter(tuple(e[i] for i in J) for e in edges)
                piv=Counter(tuple(y[i] for i in J) for y in ys)
                for pat,num in mu.items():
                    left=sum(k for vec,k in piv.items() if all(not e or (e==1)==bool(v) for e,v in zip(pat,vec)))
                    right=sum(k for vec,k in piv.items() if all(not e or (e==-1)==bool(v) for e,v in zip(pat,vec)))
                    assert num<=min(left,right)
                    bound=Fraction(((b//2+1)**2*(c//2+1)**2)**2)
                    for i,e in zip(J,pat):
                        if e:bound*=rates[i]*(1-rates[i])
                    assert Fraction(left*right,R*R)<=bound
    return dict(cases=total,low_diversity=bad,disjoint_edges=disjoint)

def arcprob(u,v,P):
    # For primitive positive l,r, the two periodic arcs are represented
    # by radii r/P and l/P after scaling the common circle by lr.
    if u==0 or v==0:return Fraction(2,P)
    u=abs(u);v=abs(v);g=gcd(u,v);u//=g;v//=g
    D=u*v*P
    result=0
    for i in range(-((u+v)//P),1+(u+v)//P):
        result+=max(0,min(v,i*P+u)-max(-v,i*P-u))
    return Fraction(result,D)

def arc_tests():
    cases=0;worst=0
    for P in (4,8,16,32,64,128):
        for u in range(0,193):
            for v in range(1,193):
                H=max(u,v)//gcd(u,v)
                pr=arcprob(u,v,P)
                base=Fraction(1,P*P)+Fraction(1,P*H)
                assert pr<=8*base
                worst=max(worst,float(pr/base))
                cases+=1
    return dict(cases=cases,worst_ratio=worst)

def bucket(v,r,B,D):
    return ((v*r)%D)*B//D

def join(X,Y,a,b,P,S,D,i,j,l):
    xs=[(u,x) for u,x in enumerate(X) if bucket(x,a,P,D)==i]
    ys=sorted(((b*y)%D,v) for v,y in enumerate(Y) if bucket(y,a,P,D)==j)
    prefix=[]; spans=[]
    for u,x in xs:
        low=(D//S*l-b*x)%D
        high=low+D//S
        strips=[(low,min(high,D))]
        if high>D:strips.append((0,high-D))
        for lo,hi in strips:
            start,end=bisect_left(ys,(lo,-1)),bisect_left(ys,(hi,-1))
            if start==end: continue
            prefix.append((prefix[-1] if prefix else 0)+end-start)
            spans.append((u,start))
    def unrank(index):
        pos=bisect_right(prefix,index)
        u,start=spans[pos]
        return u,ys[start+index-(prefix[pos-1] if pos else 0)][1]
    return (prefix[-1] if prefix else 0),unrank

def select(n,k,source):
    # Partial Fisher-Yates with sparse swaps.
    swaps={}
    for i in range(k):
        j=source.randrange(i,n)
        rank=swaps.get(j,j)
        swaps[j]=swaps.get(i,i)
        yield rank

def subsample_tests():
    from math import factorial
    class Draws:
        def __init__(self,draws):
            self.draws=iter(draws)
        def randrange(self,lo,hi):
            j=next(self.draws)
            assert lo<=j<hi
            return j
    cases=0
    for n in range(1,8):
        for k in range(1,n+1):
            freq=Counter()
            for draws in product(*(range(i,n) for i in range(k))):
                res=tuple(sorted(select(n,k,Draws(draws))))
                assert len(set(res))==k
                freq[res]+=1
                cases+=1
            assert len(freq)==comb(n,k) and set(freq.values())=={factorial(k)}
    return dict(draw_sequences=cases)

def join_tests():
    D=1<<20
    instances=queries=marked=0
    families=[(1,2,4,8,1,2,4,8),(1,2,4,8,2,4,8,16),(1,3,7,21,2,6,14,42)]
    families+= [tuple(rng.sample(range(1,110),8)) for _ in range(500)]
    for w in families:
        X=sums(w[:4]);Y=sums(w[4:])
        if len(set(X))<16 or len(set(Y))<16:continue
        buckets=grouped((x+y,(u,v)) for u,x in enumerate(X) for v,y in enumerate(Y))
        edges=[(s,t) for l in buckets.values() for s,t in zip(l[::2],l[1::2])]
        if not edges:continue
        instances+=1
        for trial in range(12):
            a=rng.randrange(D);b=rng.randrange(D)
            P=rng.choice([2,4,8]); S=rng.choice([1,2,4,8])
            pivot=lambda z:(bucket(X[z[0]],a,P,D),bucket(Y[z[1]],a,P,D),bucket(X[z[0]]+Y[z[1]],b,S,D))
            if trial%2:i,j,l=pivot(rng.choice(edges)[0])
            else:i,j,l=rng.randrange(P),rng.randrange(P),rng.randrange(S)
            size,unrank=join(X,Y,a,b,P,S,D,i,j,l)
            ret=sorted(unrank(q) for q in range(size))
            exact=[(u,v) for u in range(16) for v in range(16) if pivot((u,v))==(i,j,l)]
            assert ret==exact
            queries+=1
            for z,t in edges:
                if z not in ret:continue
                total=X[t[0]]+Y[t[1]]
                assert bucket(total,a,P,D) in ((i+j)%P,(i+j+1)%P)
                assert bucket(total,b,S,D)==l
                marked+=1
    return dict(instances=instances,bucket_queries=queries,matched_pairs=marked)

def decode_tests():
    D=1<<28
    total=0;successful=0
    # All words and all radius-d representations for each of the small fixtures.
    for n,h,d in [(6,4,1),(7,5,2),(8,6,2)]:
        R=comb(h,d);L=1<<(R.bit_length()-1)
        P=2*L;S=2**h//P
        for trial in range(15):
            w=rng.choices(range(-50,51),k=n)
            a=rng.randrange(D);b=rng.randrange(D)
            coarse=[(a*v*L)//D for v in w]
            for x in bitvec(n):
                t=dots(w,x)
                A=bucket(t,a,P,D);B=bucket(t,b,S,D)
                for f in masks(h,d):
                    y=tuple(m^e for m,e in zip(x,f))+tuple([0]*(n-h))
                    z=tuple(m-e for m,e in zip(x,y))
                    j=dots(coarse,y)%L
                    assert any((A*L//P-j+i)%L==dots(coarse,z)%L for i in range(-n-2,n+3))
                    pivot=dots(w,y); corr=dots(w,z)
                    assert bucket(pivot,a,P,D) in ((A-bucket(corr,a,P,D))%P,(A-bucket(corr,a,P,D)-1)%P)
                    assert bucket(pivot,b,S,D) in ((B-bucket(corr,b,S,D))%S,(B-bucket(corr,b,S,D)-1)%S)
                    total+=1
                    successful+=int(pivot+corr==t)
    return dict(representations=total,matched=successful)

if __name__=='__main__':
    result={}
    for f in (reps_and_guard,arc_tests,join_tests,subsample_tests,decode_tests):
        result[f.__name__]=f()
        print(f.__name__,result[f.__name__],flush=True)
    print('All finite checks passed.')
