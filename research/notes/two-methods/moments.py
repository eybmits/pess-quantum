"""Small exact checks for the two rotations in Sections 5 to 7.
Integrate piecewise-constant events over a unit square by integer area.
The deliberately tight caps are for testing, not the asymptotic algorithm."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")

def sums(w):
    return [sum(a for i, a in enumerate(w) if mask >> i & 1)
            for mask in range(1 << len(w))]

def segments(periods):
    # All bucket boundaries for floor(m * fractional_part(a * rotation)).
    periods = set(periods) - {0}
    size = lcm(*periods)
    ends = sorted({k*(size//m) for m in periods for k in range(m+1)})
    return size,[(s,t-s) for s,t in zip(ends,ends[1:])]

def bucket(a,m,x,scale):
    return (a*x % scale)*m//scale

def test(left,right,P,S):
    X,Y=sums(left),sums(right)
    assert len(X)==len(set(X))==len(Y)==len(set(Y))==8
    # h=3, d=1. There are 3 pivots per word, P0=2.
    assert P*S==8 and P%2==0
    by_sum=defaultdict(list)
    for i,j in product(range(8),repeat=2):
        by_sum[X[i]+Y[j]].append((i,j))
    # Every first input with a repeated total. Pick just one partner for the
    # independent label test. All witnesses count for the second moment.
    items=[(i,j,key,group[(pos+1)%len(group)][0])
           for key,group in by_sum.items() if len(group)>=2
           for pos,(i,j) in enumerate(group)]
    D=len(items)
    assert D>=2
    fine=P*P*S
    A,aseg=segments([P*x for x in X+Y]+[2*a for a in left])
    B,bseg=segments([S*x for x in list(by_sum)+X])
    alpha=[]; beta=[]
    for a,width in aseg:
        ax=[bucket(a,P,x,A) for x in X]
        ay=[bucket(a,P,y,A) for y in Y]
        coarse=sums([(2*a*x)//A for x in left])
        # Fix j0=0 throughout the coverage conditioning experiment.
        stored=[i for i in range(8) if coarse[i]%2==0]
        half_keys=[(ax[i]*P+ay[j])*S for i,j,_,_ in items]
        alpha.append((width,ax,stored,half_keys))
    for b,height in bseg:
        bx=[bucket(b,S,x,B) for x in X]
        totals=[bucket(b,S,v,B) for _,_,v,_ in items]
        beta.append((height,bx,totals))
    # Each coordinate of 'bad' is the measure for the corresponding first
    # input, irrespective of label. A retained input must have a unique label.
    area=A*B
    bad=[0]*D
    kept_bad=[0]*D
    mass=0; squares=0; tail=0; bins=0
    for width,ax,stored,half_keys in alpha:
        for height,bx,totals in beta:
            weight=width*height
            keys=[ax[i]*S+bx[i] for i in range(8)]
            loads=Counter(keys[i] for i in stored)
            # Tight lookup cap one. Test the partner at its own buckets.
            ok={i^mask for i in stored if loads[keys[i]]<=1 for mask in (1,2,4)}
            groups=defaultdict(list)
            for z,(_,_,v,partner) in enumerate(items):
                groups[half_keys[z]+totals[z]].append(z)
                if partner not in ok:
                    bad[z]+=weight
            for key,indices in groups.items():
                bins+=1
                mass+=weight*len(indices)
                squares+=weight*len(indices)**2
                if 2*len(indices)*fine>=D:
                    tail+=weight
                for z in indices:
                    if items[z][3] not in ok:
                        kept_bad[z]+=weight
    assert mass==area*D
    assert any(0<x<area for x in bad)
    assert kept_bad==bad  # P(selected and bad) = P(bad)/(P*Q)
    mu=Fraction(mass,area*fine)
    moment=Fraction(squares,area*fine)
    actual=Fraction(tail,area*fine)
    assert mu==Fraction(D,fine)
    assert actual>=mu**2/(4*moment)
    # Check the proof's upper bound for ordered pairs by a separate calculation.
    high=mu
    for k,(i,j,s,_) in enumerate(items):
        for r,(ip,jp,sp,_) in enumerate(items):
            if k==r:continue
            u,v=abs(X[i]-X[ip]),abs(Y[j]-Y[jp])
            J=max(u,v)//gcd(u,v)
            # Eq. (2): (2/P) * (2/P + 2/J), and the independent beta test.
            prob=min(1,Fraction(2,P)*min(1,Fraction(2,P)+Fraction(2,J)))
            if s!=sp:prob*=min(1,Fraction(2,S))
            high+=prob*Fraction(1,fine)
    assert moment<=high
    print(left,right,'P',P,'S',S,'tier union size',D,'rectangles',len(alpha)*len(beta),
          'E[Z]',mu,'E[Z^2]/E[Z]^2',round(float(moment/(mu*mu)),6),
          'Pr[Z >= E[Z]/2]',round(float(actual),6))
    return len(alpha)*len(beta),bins

if __name__=='__main__':
    total=checks=0
    for left,right in [((1,2,4),(1,2,4)),((1,2,4),(2,4,8)),
                      ((1,3,7),(2,3,6)),((1,2,5),(2,3,7))]:
        for P in [2,4,8]:
            count,n=test(left,right,P,8//P)
            total+=count
            checks+=n
    print('All exact rotation checks passed.',total,'rectangles and',checks,'nonempty label groups.')
