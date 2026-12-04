"""Directed rational intervals for the mixed-channel exponents (standard library)."""
from fractions import Fraction


def log_interval(value):
    """Bounds natural log exactly as a rational interval."""
    if value <= 0:
        raise ValueError("positive input required")
    power = 0
    while value < 1:
        value *= 2
        power -= 1
    while value >= 2:
        value /= 2
        power += 1

    def scaled_interval(x):
        y = (x - 1) / (x + 1)
        n = 20
        low = 2 * sum(y ** (2*i+1) / (2*i+1) for i in range(n))
        high = low + 2 * y ** (2*n+1) / ((2*n+1)*(1-y*y))
        return low, high

    lo, hi = scaled_interval(value)
    ln2 = scaled_interval(Fraction(2))
    aa, bb = sorted(power * a for a in ln2)
    return lo + aa, hi + bb


def entropy(x):
    ln2_lo, ln2_hi = log_interval(Fraction(2))
    xlo, xhi = log_interval(x)
    ylo, yhi = log_interval(1-x)
    return ((-x*xhi-(1-x)*yhi)/ln2_hi, (-x*xlo-(1-x)*ylo)/ln2_lo)


def certify(f, u, p, bound):
    h_u = entropy(u)
    h_half = entropy(u/2)
    h_p = entropy(p)
    h_resid = entropy((1-u)/2)
    a = tuple(f*v + 1-f for v in h_half)
    r = tuple(f*x/2 + (1-f)*y for x, y in zip(h_u, h_p))
    z = tuple(f*x + (1-f)*(y+p) for x, y in zip(h_resid, h_p))
    c = (z[0]-r[1], z[1]-r[0])
    t = (max(a[0]/2, r[0], a[0]-r[1], c[0]),
         max(a[1]/2, r[1], a[1]-r[0], c[1]))
    ratio = (t[0]/(2-a[0]), t[1]/(2-a[1]))
    assert a[0]+c[0]>1 and a[1]<1 and r[1]<a[0]
    assert ratio[1]<bound
    # Existing many-collision lemma with old .65 active bits scaled: p*<.111.
    short_fraction = f*u+2*(1-f)*p
    assert 1-short_fraction > Fraction('.65')
    old_table = Fraction('.325')
    old_draw = 1-(1-short_fraction)/2-(Fraction('.5')-Fraction('.111'))*Fraction('.65')
    assert max(old_table, old_draw) < t[0]
    print(f"f={float(f)} u={float(u)} p={float(p)}")
    for name, pair in [("a",a),("r",r),("c",c),("t",t),("integer",ratio)]:
        print(f"  {name}: {float(pair[0]):.12f} to {float(pair[1]):.12f}")
    print(f"  certified safe advertised exponent {float(bound)}")


if __name__ == "__main__":
    certify(*(Fraction(x) for x in ('.464', '.15', '.08', '.279')))
    certify(*(Fraction(x) for x in ('.43777', '.13077', '.084495', '.2781')))
