"""Reproduce the combined global QRACM exponent and the two 4/15 ranges."""

import json
from fractions import Fraction as F
from pathlib import Path

from short_fourier_7_26_certificate import check, hb, loglo, logup
from short_fourier_dense_certificate import main as dense


def verify_tilted(lam, alpha, fcut, suffix, target):
    b=F('.72')
    p=lam**2/(1+lam**2)
    base0=(logup(1+lam**2) - (1-alpha)*loglo((1-lam)**2/(1-alpha))-alpha*loglo(lam/alpha))/2
    assert F(1,2)>b*alpha
    base=b*base0+(F(1,2)-b*alpha)*fcut
    name='short_fourier_'+suffix+'_rows.json'
    rows=json.loads(Path(__file__).with_name(name).read_text())
    assert rows[0]['i']==4400 and rows[-1]['j']==50000 and all(a['j']==b['i'] for a,b in zip(rows,rows[1:]))
    caps=list(map(max,zip(*(check(row,p,base,b) for row in rows))))
    assert max(*caps,base,b*hb(F('.044'))[1])<target
    print(suffix,'through',fcut,'preparation, query, amplification',*(float(x) for x in caps))


def main():
    dense()
    verify_tilted(F('.308'),F('.65'),F('.756'),'7_26',F('.2687'))
    verify_tilted(F('.304'),F('.64'),F('.710'),'4_15',F(4,15))
    radius,block=F('.11'),F('.529')
    h0,h1=hb(radius); assert h1<F(1,2) and hb(2*radius)[1]/2+radius<1-h1
    recovery=max(block*(1-h0),(1-block*(1-radius))/2)
    assert max(F('.2663'),recovery)<F(4,15)<F('.2687')<F(7,26)
    print('Independent recovery:',float(recovery))


if __name__=='__main__':
    main()
