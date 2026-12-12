"""Build the arXiv upload package build/PESS_arXiv_source.tar.gz and the form text build/PESS_arXiv_metadata.txt.

arXiv compiles the TeX source and uses the supplied bibliography when a matching .bbl is present.
The package has one main file (frame.tex merged into PESS_Complete_Paper.tex), the files it
inputs, main.bbl and the Lean archive embedded by LaTeX. The script recompiles the TeX in an empty
folder using the supplied .bbl and checks its text against build/PESS_arXiv.pdf.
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
lean_archive = build / 'pess-lean.zip'


def text(pdf):
    return subprocess.run(['pdftotext', '-layout', str(pdf), '-'], capture_output=True, text=True, check=True).stdout


def write_lean_attachment_tex(path, data):
    """Ship the PDF attachment as TeX source, since upload processors can unpack nested ZIPs."""
    with path.open('w', encoding='ascii') as out:
        out.write(r"""% Lean proof sources and verification reports embedded as a PDF ASCIIHex stream.
\begingroup
\newwrite\pessHexOutput
\immediate\openout\pessHexOutput=pess-lean.hex
\def\pessHexLine#1{\immediate\write\pessHexOutput{#1}}
""")
        for start in range(0, len(data), 160):
            out.write(r'\pessHexLine{' + data[start:start + 160].hex() + '}\n')
        out.write(r"""\pessHexLine{>}
\immediate\closeout\pessHexOutput
\pdfcompresslevel=0
\immediate\pdfobj stream attr {
  /Type /EmbeddedFile /Subtype /\pdfescapename{application/zip}
  /Filter /ASCIIHexDecode /Params << /Size """ + str(len(data)) + r""" >>
} file {pess-lean.hex}
\edef\pessStream{\the\pdflastobj}
\immediate\pdfobj{<< /Type /Filespec /F (pess-lean.zip) /UF (pess-lean.zip)
  /Desc (Lean proof sources and verification reports) /EF << /F \pessStream\space 0 R >> >>}
\pdfnames{/EmbeddedFiles << /Names [(pess-lean.zip) \the\pdflastobj\space 0 R] >>}
\endgroup
""")


for folder in (stage, test):
    if folder.exists():
        shutil.rmtree(folder)
    folder.mkdir(parents=True)

# Full build with BibTeX, to get main.bbl and the list of inputs.
for path in manuscript.glob('*.tex'):
    if path.name != 'frame-icalp.tex':
        shutil.copy(path, stage / path.name)
write_lean_attachment_tex(stage / 'pess-lean-attachment.tex', lean_archive.read_bytes())
shutil.copy(manuscript / 'refs.bib', stage)
shutil.copy(manuscript / 'plainurl.bst', stage)
entry = (stage / 'PESS_Complete_Paper.tex').read_text()
assert entry.count('\\input{frame}') == 1
main = (stage / 'frame.tex').read_text() + entry.replace('\\input{frame}\n', '')
main, replacements = re.subn(r'^\\embedfile\[.*\]\{pess-lean\.zip\}$',
                             lambda _: r'\input{pess-lean-attachment}', main, flags=re.M)
assert replacements == 1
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
extracted = test / lean_archive.name
subprocess.run(['pdfdetach', '-savefile', lean_archive.name, '-o', str(extracted), str(test / 'main.pdf')], check=True)
assert extracted.read_bytes() == lean_archive.read_bytes(), 'The packaged source produced a different Lean attachment'
pages = int(re.search(r'^Pages:\s+(\d+)', subprocess.run(['pdfinfo', str(test / 'main.pdf')],
            capture_output=True, text=True, check=True).stdout, re.M).group(1))

with tarfile.open(package, 'w:gz') as archive:
    for name in files:
        archive.add(test / name, arcname=name)

# Text for the arXiv form.
abstract = re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}', (manuscript / 'abstract.tex').read_text(), re.S).group(1)
abstract = '\n'.join(' '.join(p.split()) for p in abstract.strip().split('\n\n'))
figures = len(set(re.findall(r'Figure \d+:', text(test / 'main.pdf'))))
tables = sum((test / name).read_text().count(r'\begin{tabular}')
             for name in files if name.endswith('.tex'))
title = re.search(r'\\hypersetup\{pdftitle=\{(.*?)\}\}', entry).group(1)
authors = re.search(r'pdfauthor=\{(.*?)\}', main).group(1)
metadata.write_text(f"""Title:
{title}

Authors:
{authors}

Abstract:
{abstract}

Comments:
{pages} pages, {figures} figure{'s' if figures != 1 else ''}, {tables} table{'s' if tables != 1 else ''}. All main results are verified end to end in Lean 4 in the stated computational model. The PDF includes the proof sources and replay instructions. https://github.com/eybmits/pess-quantum

Primary category: quant-ph
Cross-lists: cs.DS, cs.CC
License: CC BY 4.0

Upload: {package.relative_to(root)} (main file main.tex)
""", encoding='ascii')
shutil.rmtree(stage)
print(f'{package.relative_to(root)}: {len(files)} build files including the Lean attachment, {pages} pages, no warnings, text identical to build/PESS_arXiv.pdf')
print(f'{metadata.relative_to(root)}')
