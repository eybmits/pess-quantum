"""Build the current anonymous ICALP-preparation article in official LIPIcs style.

The September article/supplement sources and PDFs are historical artifacts.
They are not rebuilt by the current publication pipeline.
"""
from pathlib import Path
import json
import re
import subprocess
from checks.document_utils import SOURCE_KIND, SUPPLIED_PDF_PATH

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
bad = re.findall(r'^.*(?:Warning|Overfull|undefined|multiply-defined|destination with the same identifier).*$', log, re.M)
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
        'source_kind': SOURCE_KIND,
        'target_venue': 'ICALP 2027 Track A',
        'final_track_a_compliance_verified': False,
        'supplied_pdf': SUPPLIED_PDF_PATH,
        'supplied_pdf_byte_identity_claimed': False,
    }
}
(build / 'document_build.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
