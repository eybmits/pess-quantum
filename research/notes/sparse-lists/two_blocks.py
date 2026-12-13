"""Two-block QRACM costs and finite checks of pivot and correction counts.
This verifies exact rates and small combinatorial identities, not quantum gates.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product,combinations
from math import comb
from average_check import entropy,log2_bounds

def H(v):return entropy([v,1-v])
def check_rates():
    # Bound the radius where H(p)=1/2 for the one-block cost schedule.
    pl=F('.110027864');pu=F('.110027865')
    assert H(pl)[1]<F(1,2)<H(pu)[0]
    assert F(1,2)/(3-2*pl)>F('.17985972')
    assert F(1,2)/(3-2*pu)<F('.17985973')
    assert (1-pu)*log2_bounds((1-pu)/pu)[0]>1
    print('single-radius threshold strictly between 0.17985972 and 0.17985973')
    s=F('.1794');a=1-s
    b,c,p,u=map(F,('.3232','.08708','.09982','.16369'))
    assert b+c<=a/2
    r=[b*j+c*k/2 for j,k in zip(H(p),H(u))]
    y=[b+c*k for k in H(u/2)]
    z=[b*(j+p)+c*k for j,k in zip(H(p),H((1-u)/2))]
    e=y[1]+z[1]-r[0]-b-c
    assert y[0]+z[0]>r[1]+b+c
    assert y[1]<a-s
    assert 0<y[0]-r[1] and max(y[1]-r[0],r[1])<s
    assert y[1]<2*(b+c)
    assert b+c-z[1]+r[0]>0
    bounds={'injection':(a/2*log2_bounds(3)[1]-s)/2,
             'sampler and recovery':(a-b-c+z[1]-r[0])/2,
             'draws':s+e/2,'partner':(1-s+e-y[0])/2}
    assert max(bounds.values())<F('.249987')
    print('R, Y, Z, e',*['%.12f'%float(x) for x in (r[1],y[1],z[1],e)])
    print('preparation',float(max(y[1]-r[0],r[1])))
    for label,v in bounds.items():print(label,round(float(v),11))

def checked_counts(b,c,d,g,tail):
    # b,c are even. d flips in each direction on B, g retained on C.
    n=b+c+tail
    pivots=[x+(0,)*tail for x in product((0,1),repeat=b+c)
            if sum(x[:b])==b//2 and sum(x[b:])==g]
    corrections=[]
    for plus in combinations(range(b),d):
        for minus in combinations([i for i in range(b) if i not in plus],d):
            first=tuple(int(i in plus)-int(i in minus) for i in range(b))
            for last in product((0,1),repeat=c+tail):
                if sum(last[:c])==c//2-g:corrections.append(first+last)
    R=comb(b//2,d)**2*comb(c//2,g)
    Y=comb(b,b//2)*comb(c,g)
    Z=comb(b,d)*comb(b-d,d)*comb(c,c//2-g)*(2**tail)
    balanced=comb(b,b//2)*comb(c,c//2)*(2**tail)
    assert Y==len(pivots) and Z==len(corrections)
    # Superincreasing fixture with a nontrivial complement.
    w=[(1 if i%3 else -1)*2**i for i in range(n)]
    def val(x):return sum(u*v for u,v in zip(x,w))
    observed=Counter();degrees=Counter()
    for v in pivots:
        for corr in corrections:
            x=tuple(i+j for i,j in zip(v,corr))
            if min(x)<0 or max(x)>1:continue
            assert val(x)==val(v)+val(corr)
            assert sum(x[:b])==b//2 and sum(x[b:b+c])==c//2
            observed[x]+=1
            degrees[v]+=1
    assert len(set(map(val,pivots)))==Y
    assert len(observed)==balanced and set(observed.values())=={R}
    assert len(degrees)==Y and set(degrees.values())=={balanced*R//Y}
    # For every label, target bucket and witness, verify the address key.
    P=5;Q=P*7
    by=Counter()
    for x in observed:
        r=val(x)%Q
        for v in pivots:
            corr=tuple(i-j for i,j in zip(x,v))
            if corr[:b].count(1)!=d or corr[:b].count(-1)!=d or min(corr[b:])<0:continue
            j=val(v)%P
            assert val(corr)%P==(r-j)%P
            assert val(v)%Q==(r-val(corr))%Q
            by[x]+=1
    assert observed==by
    return Y*Z,balanced*R

if __name__=='__main__':
    check_rates()
    totals=[checked_counts(b,c,d,g,t) for b,c,t in [(2,2,1),(4,2,0),(4,4,1),(6,2,0)]
            for d in range(1+b//2) for g in range(1+c//2)]
    print('small shapes',len(totals),'raw pairs',sum(x for x,y in totals),
          'valid representations',sum(y for x,y in totals))
