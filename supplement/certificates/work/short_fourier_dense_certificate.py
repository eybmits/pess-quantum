"""Verify the frozen mixed Boolean-table bound beyond modular deficit q^.756."""
from fractions import Fraction as F
from skew_low_certificate import entropy, hb


def main():
    a = [F(0), F(0)]
    z = [F(0), F(0)]
    r = [F(0), F(0)]
    diameter = F(0)
    for mass,s,v in [(F('.64'), F('.922'), F(0)), (F('.36'), F('.061'), F('.061'))]:
        h_a = hb((1+s-v)/2)
        h_z = entropy((s/2,1-(s+v)/2,v/2))
        radius = min(s,1-s)+min(v,1-v)
        diameter += mass*radius
        for i in (0,1):
            a[i] += mass*h_a[i]
            z[i] += mass*h_z[i]
            r[i] += mass*(hb(s)[i]+hb(v)[i])/2
    assert diameter<F('.17')
    e=a[1]+z[1]-r[0]-1
    d=F('.756')
    rates=(r[1],a[1]-r[0],1-d+e/2,(2-d-a[0]+3*e/2)/3)
    assert max(rates)<F(4,15)
    print("Preprocessing and amplified frozen-table searches:",*(float(x) for x in rates))
    print("Certified deficit range f >= 0.756")


if __name__=="__main__":
    main()
