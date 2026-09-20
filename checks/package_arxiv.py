"""Package only the complete paper's TeX dependency tree, bibliography and figure.

This prepares a local source upload candidate. It does not submit to arXiv or
claim identity with an arXiv-processed PDF. Build the paper before running it.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import zipfile

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, default=root/'dist/PESS_arXiv_sources.zip')
args = parser.parse_args()
manuscript = root/'manuscript'
entry = manuscript/'PESS_Complete_Paper.tex'
files = {}
visited = set()


def collect(path):
    path = path.resolve()
    if path in visited:
        return
    visited.add(path)
    content = path.read_text()
    name = 'main.tex' if path == entry.resolve() else path.relative_to(manuscript).as_posix()
    files[name] = path.read_bytes()
    # The manuscript uses simple literal input names, one per source statement.
    uncommented = re.sub(r'(?m)(?<!\\)%.*$', '', content)
    for stem in re.findall(r'\\input\{([^}]+)\}', uncommented):
        collect(manuscript/(stem if stem.endswith('.tex') else stem+'.tex'))
    for figure in re.findall(r'\\includegraphics(?:\[[^]]*\])?\{([^}]+)\}', uncommented):
        asset = manuscript/'figures'/figure
        if not asset.suffix:
            asset = asset.with_suffix('.pdf')
        files[asset.relative_to(manuscript).as_posix()] = asset.read_bytes()
    for bib in re.findall(r'\\bibliography\{([^}]+)\}', uncommented):
        for stem in bib.split(','):
            asset = manuscript/(stem.strip()+'.bib')
            files[asset.relative_to(manuscript).as_posix()] = asset.read_bytes()


collect(entry)
bbl = root/'build/PESS_Complete_Paper.bbl'
assert bbl.is_file(), 'Build the complete paper with BibTeX first.'
files['main.bbl'] = bbl.read_bytes()
assert sum(b'\\documentclass' in data for n,data in files.items() if n.endswith('.tex')) == 1
assert all(n.endswith(('.tex','.bib','.bbl','.pdf')) for n in files)
args.output.parent.mkdir(parents=True, exist_ok=True)
with zipfile.ZipFile(args.output, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
    for name,data in sorted(files.items()):
        archive.writestr(name,data)
with zipfile.ZipFile(args.output) as archive:
    assert archive.testzip() is None
report = {'status':'PACKAGED_LOCAL_CANDIDATE', 'entrypoint':'main.tex',
          'archive':str(args.output.resolve().relative_to(root)) if args.output.resolve().is_relative_to(root) else str(args.output.resolve()), 'archive_sha256':hashlib.sha256(args.output.read_bytes()).hexdigest(),
          'files':{n:hashlib.sha256(d).hexdigest() for n,d in sorted(files.items())},
          'arxiv_submitted':False, 'arxiv_server_pdf_identity_verified':False,
          'scope':'Minimal TeX sources, cited BibTeX database, built main.bbl and required vector figures. No internal checklists, logs, proof binaries or unrelated documents.'}
(root/'checks/arxiv_package.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='files'},indent=2))
