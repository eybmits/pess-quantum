"""Run the finite and parameter certificates included with this proof draft."""
from fractions import Fraction as F
from pathlib import Path
import subprocess
import sys


def main():
    if not __debug__:
        raise SystemExit('Run python3 verify.py without -O so assertions are active.')
    root = Path(__file__).resolve().parent
    work = root / 'work'
    for name in (
        'short_boolean_bounds.py',
        'skew_02727_certificate.py',
        'skew_finite_checks.py',
        'short_bounds.py',
        'finite.py',
        'join.py',
        'short_fourier_certificate.py',
        'short_fourier_7_26_certificate.py',
        'short_fourier_4_15_certificate.py',
        'short_fourier_combo.py',
        'refined_qracm.py',
    ):
        print(f'Checking {name}', flush=True)
        subprocess.run([sys.executable, '-E', '-B', str(work / name)], cwd=root, check=True)
    sys.path.insert(0, str(work))
    from join import verify_scheme
    for intermediate in ('19_70', '13_48'):
        verify_scheme(intermediate)
    d, t = F(40,57), F(20,57)
    integer = t/(2-d)
    assert d==2*t and integer==F(10,37)
    assert F('.26787')<F(11,41)<t and F(43,200)<integer
    print('All checks passed. Ordinary RAM: 10/37 and 20/57. QRACM: 43/200 and 0.26787 < 11/41.')


if __name__ == '__main__':
    main()
