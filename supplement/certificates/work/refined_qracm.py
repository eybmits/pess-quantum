"""Check a single QRACM schedule for the full modular deficit range and integer lift."""
from fractions import Fraction as F
from pathlib import Path
import json
from short_fourier_7_26_certificate import check, loglo, logup
import short_fourier_dense_certificate as dense
from skew_low_certificate import hb
from join import mixed_qracm


def main():
    win,lam,alpha,cut=map(F,('.71776','.30777','.64687','.756'))
    p=lam**2/(1+lam**2)
    power=F(1,2)-win*alpha
    assert power>0
    base0=(logup(1+lam**2)-(1-alpha)*loglo((1-lam)**2/(1-alpha))-alpha*loglo(lam/alpha))/2
    base=win*base0+power*cut
    path=Path(__file__).with_name('short_fourier_7_26_rows.json')
    rows=json.loads(path.read_text())
    assert rows[0]['i']==4400 and rows[-1]['j']==50000
    assert all(a['j']==b['i'] for a,b in zip(rows,rows[1:]))
    maxima=list(map(max,zip(*(check(row,p,base,win) for row in rows))))
    # Full-key target recovery can use a separate Hamming block.
    v,r=F('.529'),F('.11')
    target=max(v*(1-hb(r)[0]),(1-v*(1-r))/2)
    assert hb(r)[1]<F(1,2) and hb(2*r)[1]/2+r<1-hb(r)[1]
    beta=F('.26787'); assert max(base,win*hb(F('.044'))[1],*maxima,target,F('.2663'))<beta<F(11,41)
    dense.main(); assert F(4,15)<beta
    print('Global QRACM modular upper rate',beta,'< 11/41. Target and layer bounds:',float(target),*(float(v) for v in maxima))
    mixed_qracm(beta, '.80247', [('.29188','.92','0'),('.22606','.925','0'),('.28450','.06','.055')],F(43,200))

if __name__=='__main__':
    main()
