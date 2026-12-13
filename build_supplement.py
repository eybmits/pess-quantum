"""Build the Lean source attachment shared by the paper's two layouts."""
import hashlib
import json
from pathlib import Path
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'checks'))
from document_utils import anonymity_findings

REPORTS = (
    'MAIN_RESULTS_VERIFICATION.json',
    'MODULAR_9_25_VERIFICATION.json',
    'INTEGER_HEADLINE_VERIFICATION.json',
    'RATIONAL_PESS_RATES_VERIFICATION.json',
    'FINITE_ABELIAN_VERIFICATION.json',
    'FINITE_COLLISION_VERIFICATION.json',
    'QRACM_COMPONENTS_VERIFICATION.json',
    'ALLOCATOR_COMPONENTS_VERIFICATION.json',
)
SETUP = """# Checking the Lean certificates in Appendix E

Use Lean 4.35.0 (selected by lean-toolchain) and Python 3. Check out mathlib4
at revision 56a005855ea17e0b0958f73ec801ae140b0a1679. In the mathlib checkout,
run `lake exe cache get` to obtain its compiled dependencies, or build it.

Run these commands from the directory containing this file, replacing PATH with
the absolute path to the built mathlib checkout.

    python3 verify.py --mathlib PATH --main-results --jobs 2 --replay-closure

This checks Theorems 1.1, 1.2, 1.3(a,b), Lemma 2.1, Theorem 2.2
and Corollary 2.3 together. The proofs use the counted hybrid execution
model and explicit cyclic-product coordinates for the group. For the
individual targets and additional checks, use the commands below.

    python3 verify.py --mathlib PATH --modular --replay-closure
    python3 verify.py --mathlib PATH --headline --replay-closure
    python3 verify.py --mathlib PATH --rational-rates --replay
    python3 verify.py --mathlib PATH --finite-abelian --replay-closure
    python3 verify.py --mathlib PATH --finite-collision --jobs 1 --replay-closure
    python3 verify.py --mathlib PATH --allocator-components --replay-closure
    python3 verify.py --mathlib PATH --qracm-components --replay-closure

The JSON files contain the recorded source hashes, axiom audits and
kernel replay logs. To record a fresh run add `--report new-report.json`.
"""


def build_lean_archive():
    source = ROOT / 'supplement' / 'lean_without_qracm'
    target = ROOT / 'build' / 'pess-lean.zip'
    files = {'README.md': SETUP.encode()}
    for name in REPORTS:
        files[name] = (source / name).read_bytes()
        hashes = json.loads(files[name])['sha256']
        for filename, expected in hashes.items():
            data = (source / filename).read_bytes()
            if hashlib.sha256(data).hexdigest() != expected:
                raise ValueError(f'{name}: source hash mismatch for {filename}')
            files[filename] = data
    for path in [source / 'verify.py', source / 'lean-toolchain',
                 *(source / 'upstream' / 'vendor_licenses').glob('*')]:
        files[path.relative_to(source).as_posix()] = path.read_bytes()
    target.parent.mkdir(exist_ok=True)
    for name, data in files.items():
        leaks = anonymity_findings(name + '\n' + data.decode())
        if leaks:
            raise ValueError(f'{name}: identifying text in PDF attachment: {leaks}')
    with zipfile.ZipFile(target, 'w', compression=zipfile.ZIP_DEFLATED) as archive:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.external_attr = 0o644 << 16
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return target


if __name__ == '__main__':
    print(build_lean_archive().relative_to(ROOT))
