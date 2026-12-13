"""Rational entropy and rank checks for the 16-row theorem in Section 7C.
All decisions use rational enclosures. Decimal approximations are for display.
"""
from functools import lru_cache
from math import comb
from average_check import F, Counter, product, log2_bounds

P=F('.073')
Z=F('.059717')
R=100000
B=(38604,62950,96220,133115,150001)
G=(14182,29348,57686,101850)
PRICES=(18624,19980,19828,19315)
E=598050
J2=77131
J4=153929
COND=36027
TIME=19980
@lru_cache(None)
def totals(p,n):
    if n==0:return {0:F(1)}
    A=Counter()
    for x,w in totals(p,n-1).items():
        A[x]+=w*(1-p)
        A[x-1]+=w*p/2
        A[x+1]+=w*p/2
    assert sum(A.values())==1
    return A

def bias(d):
    if abs(d)>1:return F(0)
    return F(1,4 if d else 2)/totals(P,16)[d]

@lru_cache(None)
def neglog(x):
    # Round outwards to keep the entropy sums small. Monotonicity of log
    # allows computing the series only on short rationals.
    sc=1<<100
    a=x*sc
    k=a.numerator//a.denominator
    assert k>0
    lo=-log2_bounds(F(k+1,sc))[1]
    hi=-log2_bounds(F(k,sc))[0]
    return F(lo*sc//1,sc),F(-((-hi*sc)//1),sc)

def ent(terms):
    lo=hi=total=F(0)
    for count,p in terms:
        if not p:continue
        L,U=neglog(p)
        lo+=count*p*L;hi+=count*p*U;total+=count*p
    assert total==1 and hi-lo<F(1,10**18)
    return lo,hi

def simple(probs):
    return ent((1,p) for p in probs)

def joint(k):
    # Each ordered k-vector with a + signs and b - signs has the same mass.
    terms=[]
    for a in range(k+1):
        for b in range(k-a+1):
            m=comb(k,a)*comb(k-a,b)
            tail=sum(q*bias(d+a-b) for d,q in totals(P,16-k).items())
            v=tail*(P/2)**(a+b)*(1-P)**(k-a-b)
            terms.append((m,v))
    return ent(terms)

def laws():
    raw=totals(P,16)
    assert [raw[d]*bias(d) for d in (-1,0,1)]==[F(1,4),F(1,2),F(1,4)]
    q=P*sum(p*bias(d+1) for d,p in totals(P,15).items())
    assert q<Z and Z<F(1,2)
    assert totals(Z,16)[0]<F(1,2)
    h=simple([Z/2,1-Z,Z/2])[1]
    assert h*R<B[0]
    print('q %.12f  cap %.6f  H(cap)+cap %.12f  zero-column mass %.12f'%(
          float(q),float(Z),float(h),float(totals(Z,16)[0])))
    for k,U in [(2,J2),(4,J4),(16,E)]:
        lo,hi=joint(k)
        assert lo*R>U if k==16 else hi*R<U
        print('entropy of',k,'rows %.12f'%float(lo))
    for j in range(4):
        size=1<<j
        pairs=Counter();sums=Counter();children=Counter()
        for x,y in product(totals(P,size),repeat=2):
            tail=sum(p*bias(d+x+y) for d,p in totals(P,16-2*size).items())
            w=totals(P,size)[x]*totals(P,size)[y]*tail
            pairs[x,y]=w;sums[x+y]+=w;children[x]+=w
        assert children[0]==1-q if j==0 else True
        child=simple(children.values())
        parent=simple(sums.values())
        Hpair=simple(pairs.values())
        g=Hpair[1]-parent[0]
        assert child[1]*R<B[j] and parent[1]*R<B[j+1] and g*R<G[j]
        print('level',j,'sum entropy %.12f  conditional split %.12f'%(
            float(child[1]),float(g)))
    both=[p*totals(P,15)[d-x]*bias(d)
          for x,p in totals(P,1).items() for d in (-1,0,1)]
    cond=simple(both)[1]-F(3,2)
    assert cond*R<COND
    print('one row given total %.12f'%float(cond))

def costs():
    a,c,e,j=PRICES
    L=15*a+7*c+3*e+j
    h=B[0]
    charges=[h-a,2*h-2*a-c,2*J2-4*a-2*c-e,2*J4-8*a-4*c-2*e-j,16*h-L-R]
    assert h<=2*TIME and all(0<u<=TIME for u in charges)
    assert sum(PRICES)<R
    probs=totals(Z,16)
    gap=F(L-16*h,R)-(4*log2_bounds(probs[0])[1]+log2_bounds(probs[1])[1])/5
    assert gap>F('.1299')
    print('one-relation example, decay exponent at least %.10f'%float(gap))
    print('rates in units of 1/100000')
    print('label cost',L,'modulus product',sum(PRICES),'row, pair, four, eight, root',charges)

def ranks(k,b):
    if k==1:return [(b,)]
    return [(v,)+rest for rest in ranks(k//2,b)
            for v in range(rest[0],rest[0]+k//2+1)]

def fibres():
    for b in (0,1):
        gaps=[]
        for r in ranks(16,b):
            if not r[0]:continue
            # At cut j give the free node sums, then descend one level at a time.
            vals=[((16>>j)-r[j])*B[j]+sum(((8>>i)-r[i]+r[i+1])*G[i]
                    for i in range(j)) for j in range(5)]
            if b:vals.append((16-r[0])*COND)
            gamma=E-min(vals)
            gap=gamma-b*R-sum((v-b)*p for p,v in zip(PRICES,r))
            assert gap>0,(r,vals,gap)
            gaps.append((gap,r))
        assert len(gaps)==269+b and min(gaps)[0]==(31 if b else 366)
        print('b',b,'classes',len(gaps),'min gap',min(gaps),'second',sorted(gaps)[1])

if __name__=='__main__':
    laws()
    costs()
    fibres()
