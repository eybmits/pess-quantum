"""Build the arXiv upload package build/PESS_arXiv_source.tar.gz and the form text build/PESS_arXiv_metadata.txt.

arXiv compiles the TeX source itself and does not run BibTeX. So the package has one main file
main.tex (frame.tex merged into PESS_Complete_Paper.tex, so that only main.tex contains
\\documentclass), the files it inputs and main.bbl. The script compiles the package once more in an
empty folder without BibTeX, as arXiv does, and fails unless that gives the text of
build/PESS_arXiv.pdf without any LaTeX warning.
"""
import re
import shutil
import subprocess
import tarfile
from pathlib import Path

root = Path(__file__).resolve().parent
manuscript = root / 'manuscript'
build = root / 'build'
stage = build / 'arxiv_source'
test = build / 'arxiv_source_test'
package = build / 'PESS_arXiv_source.tar.gz'
metadata = build / 'PESS_arXiv_metadata.txt'


def text(pdf):
    return subprocess.run(['pdftotext', '-layout', str(pdf), '-'], capture_output=True, text=True, check=True).stdout


for folder in (stage, test):
    if folder.exists():
        shutil.rmtree(folder)
    folder.mkdir(parents=True)

# Full build with BibTeX, to get main.bbl and the list of inputs.
for path in manuscript.glob('*.tex'):
    if path.name != 'frame-icalp.tex':
        shutil.copy(path, stage / path.name)
shutil.copy(manuscript / 'refs.bib', stage)
shutil.copy(manuscript / 'plainurl.bst', stage)
entry = (stage / 'PESS_Complete_Paper.tex').read_text()
assert entry.count('\\input{frame}') == 1
main = (stage / 'frame.tex').read_text() + entry.replace('\\input{frame}\n', '')
(stage / 'main.tex').write_text(main)
subprocess.run(['latexmk', '-pdf', '-recorder', '-interaction=nonstopmode', '-halt-on-error', 'main.tex'],
               cwd=stage, stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT, check=True)
inputs = sorted({line[len('INPUT ./'):] for line in (stage / 'main.fls').read_text().splitlines()
                 if line.startswith('INPUT ./') and line.endswith('.tex')})
files = ['main.tex'] + [name for name in inputs if name != 'main.tex'] + ['main.bbl']

# The package, compiled as arXiv does: no BibTeX, three runs.
for name in files:
    shutil.copy(stage / name, test / name)
for _ in range(3):
    subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'main.tex'],
                   cwd=test, stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT, check=True)
log = (test / 'main.log').read_text(errors='replace')
warnings = re.findall(r'^(?:LaTeX|Package \w+) Warning.*$', log, re.M)
assert not warnings, warnings
assert sum('\\documentclass' in (test / name).read_text() for name in files if name.endswith('.tex')) == 1
assert text(test / 'main.pdf') == text(build / 'PESS_arXiv.pdf'), 'run make paper first'
pages = int(re.search(r'^Pages:\s+(\d+)', subprocess.run(['pdfinfo', str(test / 'main.pdf')],
            capture_output=True, text=True, check=True).stdout, re.M).group(1))

with tarfile.open(package, 'w:gz') as archive:
    for name in files:
        archive.add(test / name, arcname=name)

# Text for the arXiv form.
abstract = re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}', (manuscript / 'abstract.tex').read_text(), re.S).group(1)
abstract = '\n'.join(' '.join(p.split()) for p in abstract.strip().split('\n\n'))
figures = len(set(re.findall(r'Figure \d+:', text(test / 'main.pdf'))))
tables = len(set(re.findall(r'Table \d+:', text(test / 'main.pdf'))))
title = re.search(r'\\hypersetup\{pdftitle=\{(.*?)\}\}', entry).group(1)
authors = re.search(r'pdfauthor=\{(.*?)\}', main).group(1).replace('W\\"olckert', 'Wölckert')
url = re.search(r'\\url\{(https://github\.com/[^/}]+/[^/}]+)', main).group(1)
metadata.write_text(f"""Title:
{title}

Authors:
{authors}

Abstract:
{abstract}

Comments:
{pages} pages, {figures} figure{'s' if figures != 1 else ''}, {tables} table{'s' if tables != 1 else ''}. Lean 4 development and verification scripts: {url}

Primary category: quant-ph
Cross-lists: cs.DS, cs.CC
License: CC BY 4.0

Upload: {package.relative_to(root)} ({len(files)} files, main file main.tex)
""")
shutil.rmtree(stage)
print(f'{package.relative_to(root)}: {len(files)} files, {pages} pages, no warnings, text identical to build/PESS_arXiv.pdf')
print(f'{metadata.relative_to(root)}')
