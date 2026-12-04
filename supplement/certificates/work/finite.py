"""Independent small-instance checks of the tilted Fourier split and one-bit moment bounds."""
from cmath import exp
from fractions import Fraction as F
from itertools import product
from math import comb, pi, sqrt


def verify_layers(weights, modulus):
    n=len(weights)
    level_counts=[[0]*modulus for _ in range(n+1)]
    for bits in product((0,1), repeat=n):
        level_counts[sum(bits)][sum(b*a for a,b in zip(weights,bits))%modulus]+=1
    counts=list(map(sum, zip(*level_counts)))
    excess=[v-1 for v in counts]
    energy=sum(x*x for x in excess)
    assert energy>0 and 2*sum(x*x for x,v in zip(excess,counts) if v>=2)>=energy
    lam=.2; alpha=.47; p=lam**2/(1+lam**2)
    lower=sqrt(((1-lam)**2/(1-alpha))**(1-alpha)*(lam/alpha)**alpha/(1+lam**2))
    spectrum=[[0j]*modulus for _ in range(n+1)]
    for t in range(modulus):
        phases=[exp(2j*pi*t*v/modulus) for v in range(modulus)]
        target=sum(a*z for a,z in zip(excess,phases))
        weighted=[lam**k/(1+lam**2)**(n/2)*sum(a*z for a,z in zip(layer,phases)) for k,layer in enumerate(level_counts)]
        tilt=1
        for a in weights:
            tilt*=(1+lam*phases[a%modulus])/sqrt(1+lam**2)
        assert abs(sum(weighted)-tilt)<1e-8
        assert abs(tilt)+1e-8>=lower**n*abs(target)**alpha
        k=max(range(n+1),key=lambda j:abs(weighted[j]))
        spectrum[k][t]=target
        if abs(target)>1e-8:
            c=sqrt(comb(n,k)*p**k*(1-p)**(n-k))
            Wk=sum(a*z for a,z in zip(level_counts[k],phases))/sqrt(comb(n,k))
            assert abs(Wk)+1e-8>=lower**n*abs(target)**alpha/((n+1)*c)
    inverse=[[sum(a*exp(-2j*pi*t*v/modulus) for t,a in enumerate(layer))/modulus for v in range(modulus)] for layer in spectrum]
    assert all(abs(sum(row[v] for row in inverse)-excess[v])<1e-8 for v in range(modulus))
    total=sum(abs(y)**2 for row in inverse for y in row)
    good=sum(abs(row[v])**2 for row in inverse for v,k in enumerate(counts) if k>=2)
    assert abs(total-energy)<1e-7 and good+1e-7>=energy/(2*(n+1))
    for row in level_counts:
        ordered=sum(k*(k-1) for k in row)
        assert sum(k for k in row if k>1)<=ordered
        assert sum(k*k for k in row if k>1)<=2*ordered


def verify_moments():
    samples=0
    for u,h,rho,z in product((.01,.1,.5,1.),(.1,.5,.9,1.),(.01,.3,.7,.95),(0.,.1,.5,.9,1.)):
        s=1+u; t=1+u*(1-h+h*rho*rho)
        def norm_sum(x, exponent):return ((1+x)**exponent+(1-x)**exponent)/2
        actual=(1-h)*norm_sum(z,s)+h*norm_sum(rho*z,s)
        assert actual <= norm_sum(z,t)**(s/t)+1e-12
        samples+=1
    return samples


if __name__=='__main__':
    cases=0
    for n in (3,4,5):
        for q in (2**n-1,2**n-3,2**(n-1)+1):
            for weights in (list(range(1,n+1)),[0]*n,[2**i for i in range(n)],[(i*i+3*i-2)%q for i in range(n)]):
                verify_layers(weights,q); cases+=1
    print('Finite Fourier checks:',cases,'instances. One-bit moment checks:',verify_moments())
