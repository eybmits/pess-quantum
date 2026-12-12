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

The archive contains the Lean sources, verification scripts and eight reports.
The paper repository is optional. Run the commands from this directory with
Python 3, Git and Lean 4.35.0 (selected by lean-toolchain).

## Reproduce the main results

For a fresh mathlib installation, choose an unused directory for MATHLIB.
If you already have this revision built, set MATHLIB to its path and skip
the clone, checkout and cache commands.

    MATHLIB="$PWD/../mathlib4"
    git clone https://github.com/leanprover-community/mathlib4.git "$MATHLIB"
    git -C "$MATHLIB" checkout 56a005855ea17e0b0958f73ec801ae140b0a1679
    (cd "$MATHLIB" && lake exe cache get)
    python3 verify.py --mathlib "$MATHLIB" --main-results --jobs 2 --replay-closure

This compiles the project from source and replays its declarations in the
Lean kernel. A successful run ends with PASS. For a separate record add
`--report new-report.json`. Compare its source hashes, axiom audits and
kernel replay with MAIN_RESULTS_VERIFICATION.json. The recorded run reused
compiled dependencies with matching transitive source hashes.

Analysis/Submission.lean proves Theorems 1.1, 1.2, 1.3(a,b) and Corollary 2.3
on the original inputs. AuditSubmission.lean checks these statements together
with Lemma 2.1 (Analysis/FiniteAbelianExcess.lean) and Theorem 2.2
(Analysis/FiniteAbelianComplexity.lean). The algorithms use the counted
execution model in upstream/PESS/HybridExecution.lean and explicit products
of cyclic groups. The audit allows only propext, Classical.choice and Quot.sound.

## Optional individual checks

    python3 verify.py --mathlib "$MATHLIB" --modular --replay-closure
    python3 verify.py --mathlib "$MATHLIB" --headline --replay-closure
    python3 verify.py --mathlib "$MATHLIB" --rational-rates --replay
    python3 verify.py --mathlib "$MATHLIB" --finite-abelian --replay-closure
    python3 verify.py --mathlib "$MATHLIB" --finite-collision --jobs 1 --replay-closure
    python3 verify.py --mathlib "$MATHLIB" --allocator-components --replay-closure
    python3 verify.py --mathlib "$MATHLIB" --qracm-components --replay-closure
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
