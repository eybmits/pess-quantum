"""Export anonymous supplied artifacts and the checked replay wrapper."""
from pathlib import Path
import hashlib
import json
import zipfile
from document_utils import ROOT, anonymity_findings

def sha(data):
    return hashlib.sha256(data).hexdigest()

sup = ROOT/'supplement'
manifest = json.loads((sup/'supplied_manifest.json').read_text())
files = {}
for name, expected in manifest['files'].items():
    path = (sup/'supplied'/name).resolve()
    assert path.is_relative_to((sup/'supplied').resolve()) and not path.is_symlink()
    data = path.read_bytes()
    assert sha(data) == expected, name
    files['supplied/'+name] = data
for name in ('reproduce.py','requirements.txt'):
    files[name] = (sup/name).read_bytes()
files['supplied_manifest.json'] = (json.dumps({'files':manifest['files']},indent=2)+'\n').encode()
files['README.md'] = b'''# Anonymous supplementary material

Supplement to Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum.
The nineteen original files, including their reported outputs, are unchanged under supplied/.
The checked wrapper verifies all subprocess exits and the C violation count; prefer it to the
original run_all.sh, whose background failures may not propagate to its exit status.

Install Python 3, a C compiler and the dependencies, then run:

    python3 -m pip install -r requirements.txt
    python3 reproduce.py

The default bounded profile writes to a fresh temporary directory. Use --output to choose
another fresh directory; --full runs the expensive complete numerical schedule.
Programs in supplied/code and what they check (Appendix H of the paper):

  structure_check.py       Lemmas D.1, D.2, Theorem 1.4 and the exact form of the stability
                           inequality on 23,866 sorted lists; on 62,689 PESS instances with up
                           to 14 numbers: 1 <= A < 21F, Lemmas D.5 and D.6, Lemma D.7 with the
                           lifting of sampled collisions (Cases 0, 1, 2: 36,751 / 13,161 /
                           12,777), Lemma D.8 with the block identity on 17,731 instances,
                           and the sampler relations of Appendix B for 57,854 kernels.
  stability_exhaustive.c   Lemmas D.1, D.2 and Theorem 1.4 on all sorted lists in five ranges,
                           about 251 million lists; the extremal ratios of Remark D.3.
  stability_search.c       The family of Remark D.3 for k <= 16 and a randomised local search
                           for large A/D and A/F.
  sampler_check.py         Lemma F.1 on 600 random instances over 12 groups, the collision
                           probability of linear bins, and the bound of Lemma A.1 for L < 200.
  dense_bin_check.py       Random instances with 20 and 22 numbers that sum to about 2^(n-1):
                           bin search costs 1.03 to 1.04 times sqrt(N)/p for 2^3 <= p <= 2^12.
  dense_moments_check.py   The moment bounds of Lemma C.3, computed exactly, in 1,150
                           configurations with at most 13 numbers and S <= 64.
  avgcase_tree.py          Exploratory heuristic for random inputs; not used by any proof.

All runs use fixed seeds and reported no failure.

To compile the unchanged core-only proof as well, supply Lean 4.24.0:

    python3 reproduce.py --lean /path/to/lean-4.24.0/bin/lean

A fresh Lean 4.24.0 compilation and bounded numerical replay passed during preparation.
The complete numerical schedule was not rerun. The Lean file covers the written rank-strip,
carry and kernel-lifting statements under their hypotheses. Stability, kernel-index existence,
core excess and quantum algorithms/resource bounds are outside its scope. Finite tests and
exploratory average-case simulations do not establish general or asymptotic claims.
'''
for name, data in files.items():
    findings = anonymity_findings(data.decode('utf-8'))
    assert not findings, (name, findings)
out = ROOT/'dist/PESS_ICALP_supplement.zip'
out.parent.mkdir(exist_ok=True)
with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for name, data in sorted(files.items()):
        info=zipfile.ZipInfo(name,date_time=(1980,1,1,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o100644<<16
        z.writestr(info,data,compresslevel=9)
with zipfile.ZipFile(out) as z:
    assert z.testzip() is None
report={'status':'PASS', 'archive':'dist/PESS_ICALP_supplement.zip',
        'archive_sha256':sha(out.read_bytes()), 'original_members_unchanged':19,
        'files':{name:sha(data) for name,data in sorted(files.items())},
        'anonymous_text_scan':'PASS', 'scope':'Anonymous supplied files plus checked wrapper and dependencies; excludes private audit records and machine paths.'}
(ROOT/'checks/supplement_package.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='files'},indent=2))
