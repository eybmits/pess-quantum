"""Finite endpoint certificates for the restricted amplitude amplification calculation."""
from fractions import Fraction as F
from average_check import entropy,log2_bounds

def column(s):
    v=[1,1+3*s,3*s+3*s*s,3*s*s+s**3,s**3]
    return sum(c*c for c in v)
def overhead(z,s):
    return log2_bounds(column(s))[1]-6*z*log2_bounds(s)[0]
def lower(z,s):
    return 13*(2+6*entropy([z,1-z])[0])/16-overhead(z,s)

if __name__=='__main__':
    assert entropy([F('.062'),1-F('.062')])[0]>F(1,3)
    for a,b,u in [('0','.02','.02'),('.02','.04','.05'),('.04','.062','.09')]:
        v=[lower(F(z),F(u)) for z in [a,b]]
        assert min(v)>F('.534')
        print('interval',a,b,'parameter',u,'lower endpoint values',*[round(float(x),9) for x in v])
    for t,z in [('.2195','.04212'),('.2206','.04276'),('.2267','.0464')]:
        d=11*F(t)-overhead(F(z),F('.07'))
        print('t',t,'uniform one-direction success exponent at most',-float(d),'charged amplification at least',float(F(t)+d/2))
        if t=='.2195':assert d>F('.11448')
    for n in range(6,17):
        for k in range(2,n+1):
            bound=1<<(n-1)
            offset=bound-(1<<(n-k))
            sols={tuple(((v+offset)>>j&1)-(v>>j&1) for j in range(n-1)) for v in range(bound-offset)}
            assert len(sols)==1 and sum(map(abs,next(iter(sols))))==k-1
    print('Binary prefix identities passed through n=16')
