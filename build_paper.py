"""Build the current, self-contained article reconstructed from the supplied PDF.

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
if bad:
    raise RuntimeError(name + ':\n' + '\n'.join(bad))
report = {
    name: {
        'pdf': str(Path('build') / (name + '.pdf')),
        'latex_warnings': bad,
        'compiled': True,
        'source_kind': 'Revised editable LaTeX reconstruction of the author-supplied PDF.',
        'supplied_pdf': 'reference/PESS_STOC_accessible.pdf',
        'supplied_pdf_byte_identity_claimed': False,
    }
}
(build / 'document_build.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
