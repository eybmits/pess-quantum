"""Upper bounds for the restricted QRACM trade-off. This checks costs, not gates."""
from fractions import Fraction as F
from average_check import entropy,log2_bounds
from itertools import product
from collections import defaultdict

p=F('.11')
hp_lo,hp_hi=entropy([p,1-p])
h2p=entropy([2*p,1-2*p])[1]
log3=log2_bounds(3)[1]
assert hp_hi<F('.5')
assert 1-hp_lo<F('.50009')
assert p+h2p/2<F('.491')
assert log3<F('1.585')
print('entropy bracket checks passed',float(hp_lo),float(h2p),float(log3))

def rates(s):
    k=2*s-F('.0001')
    a=1-s
    t=(a-(1-p)*k)/2
    terms={'half test':max(s,(a*F('1.585')/2-s)/2),'table':F('.50009')*k,
           'correction DP':k/2,'relation search':F('.491')*k,
           'near sampler':a/4+(a/2-(1-p)*k)/2,
           'near recovery':(a-(1-p)*k)/2,
           'far draws':s+p*k/2,'far partner':(1-k+p*k-s)/2}
    assert k<=a/2 and s<a-k and s>=1-a
    assert max(terms.values())<=t
    assert max(terms[z] for z in ('table','correction DP','relation search'))<=s
    assert t<F('.25')
    print('memory',float(s),'k',float(k),'a',float(a),'time',float(t))
    print('  '+'  '.join('%s=%.9f'%(z,float(x)) for z,x in terms.items()))
for s in map(F,['.18','.19','.20']):rates(s)

def half_test(w,q,b):
    # All Grover predicates evaluated exhaustively for a small test.
    first=list(product((-1,0,1),repeat=b))
    by=defaultdict(list)
    for x in first:by[sum(a*d for a,d in zip(w,x))%q].append(x)
    found=False
    for y in product((-1,0,1),repeat=len(w)-b):
        z=(-sum(a*d for a,d in zip(w[b:],y)))%q
        x=next((x for x in by[z] if any(x) or any(y)),None)
        if x is not None:
            v=x+y
            assert any(v) and sum(a*d for a,d in zip(w,v))%q==0
            found=True
    all_sums=[sum(a*d for a,d in zip(w,v))%q for v in product((0,1),repeat=len(w))]
    assert found==(len(set(all_sums))<len(all_sums))
if __name__=='__main__':
    count=0
    for w in product(range(1,6),repeat=4):
        for q,b in product([7,13,16,19,29],range(5)):
            half_test(w,q,b)
            count+=1
    print('Exact split-predicate comparisons',count)

def one_radius():
    for radius,Hbar,S,T in [('0.1','0.531005','0.212402','0.22'),
                           ('0.09955','0.532433','0.213','0.21991'),
                           ('0.094882','0.547442','0.218977','0.218977')]:
        x,b,s,t=map(F,(radius,Hbar,S,T))
        l,h=entropy([x,1-x])
        assert h<F('.5') and 1-l<b
        assert F(2,5)*b<=s and s<=t and F(1,5)<=s
        assert F(2,5)*F('1.585')/3<=s and (1+x)/5<=t<F(1,4)
        print('same shape, p',radius,'table upper',float((1-l)*F(2,5)),'time',T,'cells',S)
if __name__=='__main__':one_radius()
