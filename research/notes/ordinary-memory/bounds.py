"""Directed rational checks for the ordinary-memory construction. Python 3.9+.
All comparisons use integers/Fractions. Floats are used only to print decimals.
"""
from fractions import Fraction as F
from functools import lru_cache

if not __debug__:raise SystemExit('Run with assertions enabled.')
@lru_cache(None)
def ln(x):
    assert 1<=x<=2
    v=(x-1)/(x+1)
    lo=2*sum(v**i/i for i in range(1,63,2))
    return lo,lo+2*v**63/(63*(1-v*v))

@lru_cache(None)
def lg(x):
    assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<F(2)**k:k-=1
    a,b=ln(x/F(2)**k);c,d=ln(F(2))
    return k+a/d,k+b/c

class Bound:
    def __init__(self,l,u=None):
        self.l=F(l);self.u=self.l if u is None else F(u)
        assert self.l<=self.u
    def __add__(self,x):
        x=interval(x);return Bound(self.l+x.l,self.u+x.u)
    __radd__=__add__
    def __neg__(self):return Bound(-self.u,-self.l)
    def __sub__(self,x):return self+(-interval(x))
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        x=interval(x); a=[i*j for i in [self.l,self.u] for j in [x.l,x.u]]
        return Bound(min(a),max(a))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=interval(v);assert v.l>0
        return self*Bound(1/v.u,1/v.l)
    def __str__(self):
        assert self.u-self.l<F(1,10**18)
        return '%.12f'%float(self.u)

def interval(x):return x if isinstance(x,Bound) else Bound(x)
def Q(x):return tuple(map(F,x.split()))
@lru_cache(None)
def H(x):
    x=F(x)
    assert 0<=x<=1
    if not x or x==1:return Bound(0)
    return -x*Bound(*lg(x))-(1-x)*Bound(*lg(1-x))
def S(x):return H(x)+x

def report(title,terms,t):
    print(title)
    for k,v in terms.items():
        v=interval(v)
        assert v.u<=t,(k,str(v))
        print('  %-32s %s'%(k,str(v)))
    top=max(interval(v).u for v in terms.values())
    print('  smallest margin %.12g'%float(t-top))

def inside(B,C,p,l,d,u):
    # B binary coordinates, C sparse signed coordinates with density p.
    w=p*d+(1-p)*u
    v=p*(1-d)+(1-p)*u
    j=B*H(l)+C*(p*H(d)+(1-p)*H(u))
    e=B*l+C*(S(w)+S(v)-S(p)-p*H(d)-(1-p)*H(u))
    assert 0<d<=F(1,2) and 2*w<F(1,2)
    guard=(B*H(l)+C*S(2*w))/2
    return j,e,guard

def decoder():
    b,p,q,l,w,d,f,t,s=Q('.353566 .13077 .174181 .099182 .076607 .347462 .5 .010459 .005949')
    c=1-b
    y=b+c*S(q);z=c+b*S(p);r=b*H(p)+c*H(q)
    j,e,g=inside(b,c,q,l,d,t)
    k,v,a=inside(c,b,p,w,f,s)
    assert max(j.u,k.u)<r.l
    print('decoder outer y z r',y,z,r)
    print('extra entropy V Z',e,v)
    terms={'outer guard':r/2,'inner V guard':g,'inner Z guard':a,
           'DP V':j,'DP Z':k,'V child list':(y-j+e)/2,'Z child list':(z-k+v)/2,
           'V raw matches':y-r+e,'Z raw matches':z-r+v,
           'oversized Z group':2*b*p,'final matching':y-r+b*p}
    report('Known-target recovery',terms,F('.3146'))
    assert F('.794')*F('.3146')<=F('.2499')
    assert F('.4998')/2<=F('.2499')
    print('short low-surplus branch, decoder',float(F('.794')*F('.3146')))
    return terms

def endpoints():
    A,T,p=Q('.776117 .276117 .0673')
    assert 2*A-1==2*T and F('.3146')*A<T and F('.355767')*A<T
    r=A*H(p);h=(A+r+A*p)/2
    # r also pays for direct row generation in the near modular case.
    assert r.u<2*T
    print('endpoint A, h r',h,r)
    termsA={'inner DP':0,'inner guard':0,'outer guard':r/2,
            'initial children':h/2, 'generated side':h-r,'final matches':A+A*p-2*T}
    report('A, including small modular instances',dict(termsA,**{'direct DP':r}),T)
    loadA=h-A*p
    assert loadA.u<2*T
    assert H(p).u<F('.355767') and (h-r).u/A<F('.355767') and (1+p)/3<F('.355767')
    print('modular exponent upper .355767')
    p,l,u,s=Q('.0935 .0805 .00345 .0909')
    q=1-4*s
    r=H(p);h=(1+r+p)/2
    j,v,g=inside(F(1,2),F(1,2),p,l,F(1,2),u)
    assert j.u<r.l and r.u<q
    print('endpoint B, h r j e',h,r,j,v)
    termsB={'inner DP':j,'inner guard':g,'outer guard':r/2,
            'initial children':(h-j+v)/2,'generated side':h-r+v-s,
            'final matches':1+p-2*s-q}
    report('B',termsB,T)
    assert h.u-p+2*s<1 and q+4*s==1
    # Outward rounding for the companion Lean proof of the linear combination.
    for terms,caps in ((termsA,[0,0,1380581,2761165,2761169,2761157]),
                       (termsB,[2637613,2429779,2240229,2752252,2752658,2753000])):
        assert len(terms)==len(caps)
        for v,cap in zip(terms.values(),caps):
            assert interval(v).u*10**7<=cap
    assert loadA.u<=F('.500001') and h.u-p+2*s<=F('.859073')
    print('thinning charge at A and B', loadA,h-p+2*s)
    print('budget for those charges',2*A-1,1)
    print('large fixed-mass endpoint time max',float(max(interval(v).u for v in termsB.values())))
    return termsA,termsB

def restricted():
    m,p,l,u=Q('.794 .15 .0757 .00753')
    h=m*(1+S(p))/2
    r=m*H(p)
    j,v,g=inside(m/2,m/2,p,l,F(1,2),u)
    c=F('.664')
    assert F('.702')*(1+p-H(p).u)>F('.2499')
    assert F('.75')*(1+p)-F('.2499')==F('.6126')
    assert j.u<r.l and r.u<c and m*F('.3146')<F('.2499')
    report('Additional sub-quarter cases', {
        'direct modular at .702':F('.702')*F('.355767'),
        'small surplus recovery':m*F('.3146'),
        'small surplus sampling':F('.4998')/2,
        'large surplus initial lists':(h+v-j)/2,
        'large surplus side':h-r+v,
        'large surplus root':m*(1+p)-c,
        'large surplus DP':j,
        'large surplus outer guard':r/2,
        'large surplus inner guard':g},F('.2499'))

def barrier():
    # Solve 3 H(p)=1+p. Check lower and upper enclosures with exact signs.
    lo,hi=Q('.06730018597 .06730018598')
    assert 3*H(lo).u<1+lo and 3*H(hi).l>1+hi
    B=(1+lo)/3
    assert B/(2*(1-B))>F('.2761163886')
    B=(1+hi)/3
    assert B/(2*(1-B))<F('.2761163887')
    print('restricted price floor strictly between .2761163886 and .2761163887')
if __name__=='__main__':
    decoder()
    endpoints()
    restricted()
    barrier()
