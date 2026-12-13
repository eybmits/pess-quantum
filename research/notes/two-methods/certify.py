"""Directed rational checks for the two proposed rates. Standard library only.
This verifies inequalities between exponents, not the combinatorial lemmas."""
from fractions import Fraction as F
if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")

def f(x):
    return F(str(x))

def ln_unit(x):
    # Evaluate log(x) for 1 <= x <= 2 by a positive atanh series.
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    first = 2 * sum(z**i / i for i in range(1, 81, 2))
    return first, first + 2*z**81 / (81 * (1-z*z))

L2, U2 = ln_unit(F(2))

def lg(x):
    x=F(x)
    assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x < F(2)**k:
        k-=1
    a,b=ln_unit(x/F(2)**k)
    return (k+a/U2,k+b/L2)

def H(p):
    assert 0 < p < 1
    a,b=lg(p)
    c,d=lg(1-p)
    return -p*b-(1-p)*d,-p*a-(1-p)*c

def report(label,value,ceiling):
    assert value < ceiling,(label,float(value),float(ceiling))
    print('%-42s % .12f   <  % .9f'%(label,float(value),float(ceiling)))

def rates(x,u):
    # Given the two conditional flip fractions, return entropy intervals.
    w=(x+u)/2
    y=H((1+x-u)/2)
    z=[v+w*j for v,j in zip(H(w),H(x/(x+u)))]
    r=[(v+j)/2 for v,j in zip(H(x),H(u))]
    return y,z,r

def check():
    print('Reference exponents after tuning the original radii')
    # Monotonicity of H on [0,1/2] and of 2H+p brackets each root.
    xl,xu=f('.1100278644'),f('.1100278645')
    vl,vu=f('.0948820785'),f('.0948820787')
    assert H(xl)[1]<F(1,2)<H(xu)[0]
    assert 2*H(vl)[1]+vl<1<2*H(vu)[0]+vu
    report('original ordinary bound',1/(4*(1-xu)),f('.280908'))
    report('original QRACM bound',(1+vu)/5,f('.218977'))
    t,m,b,c=map(f,('.27807','.77806989','.43755527','.34051462'))
    p,x,u=map(f,('.08443207','.00005889','.86939819'))
    assert b+c==m
    (yl,yh),(zl,zh),(rl,rh)=[[b*i+c*j for i,j in zip(B,C)]
                            for B,C in zip(rates(p,p),rates(x,u))]
    eh=yh+zh-rl-m
    g,h=f('.279'),f('.337')
    assert p<F(1,2) and x<F(1,2)<u
    assert g*g>p*(1-p) and h*h>max(x*(1-x),u*(1-u))
    guard=(b*lg(1+2*g)[1]+c*lg(1+2*h)[1])/2
    print('\nOrdinary memory')
    report('relation test',guard,f('.26651'))
    assert f('.26651') < t
    report('DP modulus',rh,t)
    report('pivot list',yh-rl,t)
    report('target scan',zh-rl,t)
    report('excess sampler',yh/2,t)
    report('dense draws',F(1,2)-yl/2+eh,t)
    report('class size within far surplus',yh,2*m-1)
    report('modular rate',max(guard,rh,yh-rl,zh-rl,yh/2)/m,f('.357385'))
    assert yh-yl<F(1,10**24)
    assert yl+zl-rh-m>0
    print('\nQRACM')
    t,a,d,k,g,p0,p1,p2=map(f,('.2149','.785105','.811','.39255','.4297','.094882','.094882','.11'))
    report('near half table',a*(1-H(p0)[0])/2,t)
    report('near sampler and two searches',a*(1+p0)/4,t)
    report('half injectivity test',d*lg(3)[1]/6,t)
    report('large table',g*(1-H(p2)[0]),t)
    report('large-distance QRACM draws',g*p2/2+(1-g)/3,t)
    report('number of draws dominates M/Delta',1-d,(1-g)/3)
    report('draw budget at most M/K',(1-g)/3,d-g)
    report('half grouping DP',d/2-t,t)
    report('largest half label fits Q',d/2-t,k)
    report('largest Q fits smaller half',k,a/2)
    report('joint hash second moment slack',1-a-t,F(0))
    report('expected matched witnesses grow',1-3*a/2-t+k,F(0))
    report('minimum far surplus exceeds K',k,2*a-1)
    report('coarse label fits first hash',k*H(p1)[1],a/2-t)
    report('partner table',k*(1-H(p1)[0]),t)
    report('partner search',(1-k+k*p1-t)/2,t)
    for p in sorted({p0,p1,p2}):
        report('radius entropy '+str(float(p)),H(p)[1],F(1,2))
        report('short test at '+str(float(p)),H(2*p)[1]/2+p+H(p)[1],F(1))
    print('\nAll inequalities passed with rational enclosures.')
if __name__=='__main__':check()
