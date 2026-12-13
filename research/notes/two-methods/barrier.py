"""Rigorous lower bound on a specific rate formula, not on PESS.
Adaptive bilinear interpolation certificate. Requires certify.py."""
from fractions import Fraction as F
from functools import lru_cache
from certify import lg
if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")

# Dual weights on r, y-r, z-r, 1/2+y/2+z-r-m, respectively.
a,b,d=F('0.1342425'),F('0.2990425'),F('0.556138')
c=1-a-b-d
assert min(a,b,c,d)>0
A=b+d/2
B=c+d
C=1-2*a
assert min(A,B,C)>0
S=1<<45

@lru_cache(None)
def chi(x):
    """Integer interval for -x log2(x), scaled by S."""
    if x==0 or x==1:return (0,0)
    lo,hi=lg(x)
    return ((-x*hi*S)//1,-((x*lo*S)//1))

def ent(x,i):
    return chi(x)[i]+chi(1-x)[i]

@lru_cache(None)
def corner(p,q):
    y=ent((1+p-q)/2,0)
    z=chi(p/2)[0]+chi(q/2)[0]+chi(1-(p+q)/2)[0]
    r=(ent(p,1)+ent(q,1))*F(1,2)
    return (A*y+B*z-C*r)/S-d

def gap(l,u):
    # Upper bound on entropy minus its secant on [l,u].
    if l==0 or u==1:return min(F(1),2*(u-l))
    return min(F(1),(u-l)**2/(4*l*(1-u)))

def prove():
    cells=[(F(0),F(1),F(0),F(1),0)]
    proved=depth=0
    worst=F(1)
    while cells:
        l,u,s,t,h=cells.pop()
        low=min(corner(p,q) for p in (l,u) for q in (s,t))
        err1=gap(l,u)
        err2=gap(s,t)
        margin=low-C*(err1+err2)/2
        if margin>=0:
            worst=min(worst,margin)
            proved+=1
            depth=max(depth,h)
            continue
        assert h<80, (l,u,s,t,low)
        if err1>=err2:
            mid=(l+u)/2
            cells.extend([(l,mid,s,t,h+1),(mid,u,s,t,h+1)])
        else:
            mid=(s+t)/2
            cells.extend([(l,u,s,mid,h+1),(l,u,mid,t,h+1)])
    print('Certified full [0,1]^2 with',proved,'terminal rectangles, maximum depth',depth)
    print('Distinct corners',corner.cache_info().currsize,'minimum certified margin >',float(worst)/2)
    print('Within the stated family, t >=',d/2,'=',float(d/2))
if __name__=='__main__':prove()
