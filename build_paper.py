"""Build the current anonymous ICALP-preparation article in official LIPIcs style.

The September article/supplement sources and PDFs are historical artifacts.
They are not rebuilt by the current publication pipeline.
"""
from pathlib import Path
import json
import re
import subprocess

root = Path(__file__).resolve().parent
build = root / 'build'
build.mkdir(exist_ok=True)
name = 'PESS_Complete_Paper'
with (build / (name + '_console.log')).open('w') as output:
    subprocess.run(
        ['latexmk', '-pdf', '-interaction=nonstopmode', '-halt-on-error',
         '-outdir=../build', name + '.tex'],
        cwd=root / 'manuscript', stdout=output, stderr=subprocess.STDOUT, check=True)
log = (build / (name + '.log')).read_text(errors='replace')
bad = re.findall(r'^.*(?:Warning|Overfull|undefined|multiply-defined).*$', log, re.M)
bib_log = build / (name + '.blg')
if bib_log.exists():
    bad.extend(re.findall(r'^.*(?:Warning--|error message|I couldn.t open).*$', bib_log.read_text(errors='replace'), re.M))
if bad:
    raise RuntimeError(name + ':\n' + '\n'.join(bad))
report = {
    name: {
        'pdf': str(Path('build') / (name + '.pdf')),
        'latex_warnings': bad,
        'layout_notices': re.findall(r'^.*Underfull.*$', log, re.M),
        'compiled': True,
        'source_kind': 'Editable reconstruction of the selected 16-page expanded author PDF, with restored title, anonymous official LIPIcs layout and a minimal scoped Lean note.',
        'target_venue': 'ICALP 2027 Track A',
        'final_track_a_compliance_verified': False,
        'supplied_pdf': 'reference/PESS_STOC_Expanded.pdf',
        'supplied_pdf_byte_identity_claimed': False,
    }
}
(build / 'document_build.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
