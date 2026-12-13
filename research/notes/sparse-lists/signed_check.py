"""Rational checks for the variant with signed extra entries."""
from average_check import F, Counter, product, entropy, dims, fibre, log2_bounds
from functools import lru_cache

@lru_cache(None)
def law(p,tilt):
    words={};mass=Counter()
    for a,b in product((0,1),repeat=2):
        for extras in product((-1,0,1),repeat=6):
            w=(a,)+extras[:3]+(-b,)+extras[3:]
            if abs(sum(w))>1:continue
            k=6-extras.count(0)
            q=(p/2)**k*(1-p)**(6-k)/4
            mass[sum(w)]+=q
            words[w]=q
    total=sum(mass.values())
    prob={w:q/((4 if sum(w) else 2)*mass[sum(w)] if tilt else total) for w,q in words.items()}
    assert sum(prob.values())==1
    return prob

def test(p,z,h,E,t,tilt):
    p,z,h,E,t=map(F,(p,z,h,E,t))
    prob=law(p,tilt)
    signed=[sum(q for w,q in prob.items() if sum(w)==d) for d in (-1,0,1)]
    assert signed[0]==signed[2] and min(signed)>F(1,5)
    assert sum(x*x for x in signed)<F(2,5)
    if tilt:assert signed==[F(1,4),F(1,2),F(1,4)]
    q=sum(v for w,v in prob.items() if w[1])
    o=sum(v for w,v in prob.items() if w[1]!=0 and w[1]==-w[2])
    # Symmetry of all six extra coordinates makes these the common rates.
    cap=F('.004')
    assert o<cap and entropy([cap,1-cap])[1]+cap < F('.042')
    assert q<z and entropy([z,1-z])[1]+z<h
    ee=entropy(prob.values())[0]
    assert ee>E and 2+6*h<=16*t and 1+6*h<12*t and 4*t<1
    gaps={}
    for b,r,c,e in dims():
        # Signed variant permits opposite pairs with an additional .042/2.
        L=fibre(b,r,c,e,h,z+F('.021'))
        gain=E-L
        if b:gain=max(gain,F('1.3'))
        cost=b+t*(r+c+e-3*b)
        assert gain>cost
        gaps[b,r,c,e]=gain-cost
    print('signed extras', 'balanced' if tilt else 'natural','t',float(t),'valid columns',len(prob))
    print('marginal %.12f  opposite %.12f  entropy %.12f  H(cap)+cap %.12f'%
          (float(q),float(o),float(ee),float(entropy([z,1-z])[1]+z)))
    for dep in [0,1]:
        v,rce=min((v,k[1:]) for k,v in gaps.items() if k[0]==dep)
        print('b',dep,'margin',v,'=',float(v),'at',rce)

def charge():
    assert sum([entropy([F('.05'),F('.95')])[0],F('.05')])>F(1,3)
    for a,b,u in [('0','.02','.01'),('.02','.04','.03'),('.04','.05','.045')]:
        u=F(u)
        v={0:1,1:1}
        for _ in range(3):
            v={j:v.get(j,0)+u*(v.get(j-1,0)+v.get(j+1,0)) for j in range(-3,5)}
        C=sum(i*i for i in v.values())
        def bound(z):
            low=entropy([z,1-z])[0]+z
            return 13*(2+6*low)/16-log2_bounds(C)[1]+6*z*log2_bounds(u)[0]
        vals=[bound(F(z)) for z in [a,b]]
        assert min(vals)>F('.504')
        print('amplification check',a,b,'u',float(u),'bounds',*[round(float(x),8) for x in vals])

if __name__=='__main__':
    test('.042877','.033073','.24266','3.37608','.216',False)
    test('.044','.03346','.24492','3.38585','.21685',True)
    charge()
