"""Build the named arXiv preprint from the same sources as the anonymous ICALP draft.

The ICALP entry point stays the single source of truth. This script derives the
arXiv entry point from it by a fixed list of front-matter substitutions, each of
which must match exactly once, so the two versions cannot drift apart. The
generated TeX file lives in build/ and never enters the anonymous ICALP package.

    python3 build_arxiv.py            # build/PESS_arXiv.pdf
    python3 build_arxiv.py --package  # also dist/PESS_arXiv_sources.zip, test-compiled
"""
from pathlib import Path
import argparse
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'checks'))
from document_utils import TEMPLATE_ASSETS, current_sources  # noqa: E402

MANUSCRIPT = ROOT / 'manuscript'
ENTRY = MANUSCRIPT / 'PESS_Complete_Paper.tex'
BUILD = ROOT / 'build'
NAME = 'PESS_arXiv'

# Author metadata for the public version. Everything else comes from ENTRY.
AUTHOR = r'\author{Markus Baumann}{LMU Munich, Germany}{}{}{}'
AUTHOR_RUNNING = r'\authorrunning{M. Baumann}'
COPYRIGHT = r'\Copyright{Markus Baumann}'
SUPPLEMENT = r'are available from the author; see \cref{app:artefacts}.'

SUBSTITUTIONS = (
    # Named version: no anonymous placeholders, no reviewer line numbers.
    ('[a4paper,UKenglish,cleveref,autoref,anonymous,numberwithinsect]',
     '[a4paper,UKenglish,cleveref,autoref,numberwithinsect]'),
    ('\\hideLIPIcs\n', '\\hideLIPIcs\n\\nolinenumbers\n'),
    (r'\author{Anonymous author(s)}{Anonymous affiliation}{}{}{}', AUTHOR),
    (r'\authorrunning{Anonymous author(s)}', AUTHOR_RUNNING),
    (r'\Copyright{Anonymous author(s)}', COPYRIGHT),
    (r'accompany this submission in anonymised form; see \cref{app:artefacts}.', SUPPLEMENT),
    ('pdfsubject={Anonymous manuscript prepared for ICALP 2027 Track A}', 'pdfsubject={Preprint}'),
    # A preprint starts the introduction below the abstract.
    ('\\end{abstract}\n\n\\clearpage\n', '\\end{abstract}\n\n'),
)


def arxiv_entry():
    text = ENTRY.read_text()
    for old, new in SUBSTITUTIONS:
        count = text.count(old)
        if count != 1:
            raise ValueError(f'{ENTRY.name}: expected one occurrence of {old!r}, found {count}')
        text = text.replace(old, new)
    if 'Anonymous' in text:
        raise ValueError('Anonymous placeholder left in the arXiv entry point')
    return text


def build():
    BUILD.mkdir(exist_ok=True)
    tex = BUILD / (NAME + '.tex')
    tex.write_text(arxiv_entry())
    with (BUILD / (NAME + '_console.log')).open('w') as output:
        subprocess.run(
            ['latexmk', '-pdf', '-interaction=nonstopmode', '-halt-on-error',
             '-outdir=../build', '../build/' + tex.name],
            cwd=MANUSCRIPT, stdout=output, stderr=subprocess.STDOUT, check=True)
    log = (BUILD / (NAME + '.log')).read_text(errors='replace')
    bad = re.findall(r'^.*(?:Warning|Overfull|undefined|multiply-defined|destination with the same identifier).*$', log, re.M)
    blg = BUILD / (NAME + '.blg')
    if blg.exists():
        bad.extend(re.findall(r'^.*(?:Warning--|error message|I couldn.t open).*$', blg.read_text(errors='replace'), re.M))
    if bad:
        raise RuntimeError(NAME + ':\n' + '\n'.join(bad))
    pages = int(re.search(r'Output written on .*?\((\d+) pages', log, re.S).group(1))
    return tex, pages


def package(tex, pages, output):
    """Write a flat arXiv source archive and prove that it compiles on its own."""
    files = {'main.tex': tex.read_bytes(), 'main.bbl': (BUILD / (NAME + '.bbl')).read_bytes()}
    entry = ENTRY.resolve()
    for path in current_sources():
        if path != entry:
            files[path.relative_to(MANUSCRIPT.resolve()).as_posix()] = path.read_bytes()
    for name in (*TEMPLATE_ASSETS, 'refs.bib', 'template/LICENSE.md'):
        files[name] = (MANUSCRIPT / name).read_bytes()
    output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(output, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(info, data)
    # arXiv runs pdflatex without BibTeX on the uploaded files; do the same.
    with tempfile.TemporaryDirectory() as work:
        with zipfile.ZipFile(output) as archive:
            archive.extractall(work)
        for _ in range(3):
            subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'main.tex'],
                           cwd=work, stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT, check=True)
        log = (Path(work) / 'main.log').read_text(errors='replace')
        if re.search(r'undefined|Rerun to get', log):
            raise RuntimeError('arXiv source archive leaves undefined references')
        got = int(re.search(r'Output written on main\.pdf\s*\((\d+) pages', log).group(1))
        if got != pages:
            raise RuntimeError(f'arXiv source archive gives {got} pages, the build {pages}')
    return len(files)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--package', action='store_true', help='also write and test the arXiv source archive')
    parser.add_argument('--output', type=Path, default=ROOT / 'dist/PESS_arXiv_sources.zip')
    parser.add_argument('--check', action='store_true',
                        help='only check that the arXiv front matter still derives from the ICALP entry point')
    args = parser.parse_args()
    if args.check:
        arxiv_entry()
        print('arXiv entry point derives cleanly from', ENTRY.relative_to(ROOT))
        return
    if not shutil.which('latexmk'):
        raise SystemExit('latexmk is required')
    tex, pages = build()
    print(f'build/{NAME}.pdf: {pages} pages, no LaTeX warnings')
    if args.package:
        count = package(tex, pages, args.output)
        print(f'{args.output.relative_to(ROOT)}: {count} files, compiles standalone to {pages} pages')


if __name__ == '__main__':
    main()
