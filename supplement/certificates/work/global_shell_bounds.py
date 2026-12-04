"""Check the ordinary-RAM shell parameter inequalities with rational intervals."""
from fractions import Fraction as F
from mixed_channel_bounds import log_interval


def entropy(probs):
    assert sum(probs) == 1 and min(probs) >= 0
    ln2_lo, ln2_hi = log_interval(F(2))
    lo = hi = F(0)
    for mass in probs:
        if mass:
            log_lo, log_hi = log_interval(mass)
            lo -= mass * log_hi / ln2_hi
            hi -= mass * log_lo / ln2_lo
    return lo, hi


def mix_entropy(k, groups):
    px = [k/2, (1-k)/2, (1-k)/2, k/2]
    accum = [[F(0), F(0)] for _ in range(3)]
    radius = F(0)
    for pct, row in groups:
        mass = F(pct)
        p = list(map(F, row))
        pu = sum(q*x for q, x in zip(px, p))
        z = [F(0)] * 5
        cond = [F(0), F(0)]
        for i, (q, v) in enumerate(zip(px, p)):
            z[i] += q*v
            z[i+1] += q*(1-v)
            radius += mass*2*q*min(v, 1-v)
            for h, val in enumerate(entropy([v, 1-v])):
                cond[h] += q*val
        for out, term in zip(accum, (entropy([pu, 1-pu]), cond, entropy(z))):
            out[0] += mass*term[0]
            out[1] += mass*term[1]
    assert sum(F(pct) for pct, row in groups) == 1
    return *accum, radius


k, d, r, q, budget, min_support = map(F, ('.005','.713','.3564','.713','.3567','.17'))
a = mix_entropy(F(0), [
    ('.4328', ('0','0','.125','0')),
    ('.4927', ('0','.075','.9','0')),
    ('.0745', ('0','.075','.925','0')),
])
b = mix_entropy(k, [
    ('.40745', ('0','0','.1','1')),
    ('.35865', ('0','.075','.9','1')),
    ('.2339', ('0','.1','.9','1')),
])
for side in (a, b):
    pivot, cond, correction, radius = side
    assert pivot[1] < q and cond[0] > r and radius < F('.152')
    print("H(U), H(U|X), H(Z), radius:", *(float(z[1]) for z in side[:3]), float(radius))

ca, cb = a[2][1]-r, b[2][1]-r
gain = min_support*entropy([k/min_support, 1-k/min_support])[0]


def noise_theta(s):
    rho = 1-2*k/s
    return (1-rho*rho)/(1+rho*rho)


theta_min = noise_theta(F(1))
assert noise_theta(min_support) < F('.5')
spread = (1-d)*theta_min
cost = {
    'sampler': d/2,
    'target decoder': F('.3372'),
    'tables': max(r, a[0][1]-r, b[0][1]-r),
    'joint draws': (ca+cb+q-d-gain)/2,
    'Boolean endpoint': ca+q-d-spread,
    'signed endpoint': cb+q-d-gain,
    'short fallback': max(F('.325'), 1-(1-F('.152'))/2-(F('.5')-F('.111'))*F('.65')),
    'very dense active block': max(F('.355'), 1-F('.74')/2-(F('.5')-F('.111'))*F('.71')),
}
assert q < d+spread and max(cost.values()) < budget
assert budget/(2-d) < F('.2772')
for name, value in cost.items():
    print(f'{name:24} {float(value):.10f}')
print('integer exponent ceiling', float(budget/(2-d)))
