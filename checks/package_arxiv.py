"""Package the reconstructed article's complete, minimal TeX dependency tree.

This prepares a local source upload candidate. It does not submit to arXiv,
claim identity with an arXiv-processed PDF, or recover the author's original
LaTeX source. Build and check the reconstructed article before running it.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import zipfile
from document_utils import ROOT, SUPPLIED_PDF_SHA256, current_sources

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, default=ROOT/'dist/PESS_arXiv_sources.zip')
args = parser.parse_args()
manuscript = ROOT/'manuscript'
entry = (manuscript/'PESS_Complete_Paper.tex').resolve()
files = {}
uses_bibtex = False
for path, content in current_sources().items():
    name = 'main.tex' if path == entry else path.relative_to(manuscript).as_posix()
    files[name] = path.read_bytes()
    assert not re.search(r'\\includegraphics|\\begin\{(?:figure\*?|tikzpicture|picture)\}', content), path
    assert not re.search(r'\\externaldocument', content), 'Active article must be self-contained'
    for bib in re.findall(r'\\bibliography\{([^}]+)\}', content):
        uses_bibtex = True
        for stem in bib.split(','):
            asset = (manuscript/(stem.strip()+'.bib')).resolve()
            assert asset.is_relative_to(manuscript), asset
            files[asset.relative_to(manuscript).as_posix()] = asset.read_bytes()

if uses_bibtex:
    bbl = ROOT/'build/PESS_Complete_Paper.bbl'
    assert bbl.is_file(), 'Build the complete paper with BibTeX first.'
    files['main.bbl'] = bbl.read_bytes()
else:
    assert any(b'\\begin{thebibliography}' in data for data in files.values()), 'Missing bibliography'
assert sum(b'\\documentclass' in data for n,data in files.items() if n.endswith('.tex')) == 1
assert all(n.endswith(('.tex','.bib','.bbl')) for n in files)
pdf = ROOT/'build/PESS_Complete_Paper.pdf'
assert pdf.is_file(), 'Build the current article before packaging.'
supplied = ROOT/'reference/PESS_STOC_accessible.pdf'
assert hashlib.sha256(supplied.read_bytes()).hexdigest() == SUPPLIED_PDF_SHA256
args.output.parent.mkdir(parents=True, exist_ok=True)
with zipfile.ZipFile(args.output, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
    for name,data in sorted(files.items()):
        # Stable source content gives a stable archive hash independent of time.
        info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data, compresslevel=9)
with zipfile.ZipFile(args.output) as archive:
    assert archive.testzip() is None
report = {
    'status': 'PACKAGED_LOCAL_CANDIDATE', 'entrypoint': 'main.tex',
    'archive': str(args.output.resolve().relative_to(ROOT)) if args.output.resolve().is_relative_to(ROOT) else str(args.output.resolve()),
    'archive_sha256': hashlib.sha256(args.output.read_bytes()).hexdigest(),
    'files': {name: hashlib.sha256(data).hexdigest() for name,data in sorted(files.items())},
    'bibliography_kind': 'BibTeX database and built main.bbl' if uses_bibtex else 'Inline thebibliography in reconstructed TeX',
    'source_kind': 'Revised editable reconstruction of the author-supplied 13 October 2026 PDF.',
    'preserved_reference_pdf_sha256': SUPPLIED_PDF_SHA256,
    'local_review_pdf_sha256': hashlib.sha256(pdf.read_bytes()).hexdigest(),
    'arxiv_submitted': False, 'arxiv_server_pdf_identity_verified': False,
    'supplied_pdf_byte_identity_claimed': False,
    'scope': 'Active TeX dependency tree and bibliography only. No graphics, historical paper, original PDF, checklists, logs or proof binaries.',
}
(ROOT/'checks/arxiv_package.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='files'}, indent=2))
