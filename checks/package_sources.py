"""Package the sources of both builds and prove that each archive compiles on its own.

    dist/PESS_ICALP_sources.zip   anonymous sources of the ICALP submission
    dist/PESS_arXiv_sources.zip   the same files with the author named, for arXiv, with the
                                  supplement as ancillary files under anc/

The two archives hold the same TeX files except the frame; the ICALP archive also holds the LIPIcs class. Run after build_paper.py and
package_supplement.py. These are local candidates, not a submission or a posting; private
repository material and preserved author PDFs stay out of both.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
import zipfile
from pypdf import PdfReader
from document_utils import (ROOT, SOURCE_KIND, AUTHOR_FILE, VARIANTS, PRESERVED_REFERENCE_PDFS,
                            current_sources, manuscript_asset, anonymity_findings, pdf_anonymity_findings,
                            template_integrity, VARIANT_ASSETS, CLASS_ASSETS, FIGURE_ASSETS, figure_dependencies,
                            variant_sources, build_differences)

SUPPLEMENT = 'dist/PESS_ICALP_supplement.zip'


def collect_source_files(root=ROOT, variant='icalp'):
    """Everything one build needs to compile, as archive name -> bytes."""
    root = root.resolve()
    manuscript = root/'manuscript'
    sources = current_sources(root)
    figures = figure_dependencies(sources, root)
    files = variant_sources(variant, root)
    uses_bibtex = False
    for path, content in sources.items():
        if re.search(r'\\(?:externaldocument|includeonly|InputIfFileExists|inputminted|includepdf)\b', content):
            raise ValueError(f'Unsupported external dependency command: {path.name}')
        for bib in re.findall(r'\\bibliography\{([^}]+)\}', content):
            uses_bibtex = True
            for stem in bib.split(','):
                asset = manuscript_asset(manuscript, stem.strip()+'.bib')
                files[asset.relative_to(manuscript).as_posix()] = asset.read_bytes()
    if not uses_bibtex:
        raise ValueError('The source profile requires a BibTeX database and plainurl.')
    bbl = root/'build'/variant/'main.bbl'
    if not bbl.is_file():
        raise ValueError('Build the paper with build_paper.py before packaging.')
    files['main.bbl'] = bbl.read_bytes()
    if sum(b'\\documentclass' in data for n, data in files.items() if n.endswith('.tex')) != 1:
        raise ValueError('Expected exactly one documentclass in the active TeX tree.')
    for name, data in files.items():
        if not name.endswith(('.tex', '.bib', '.bbl')):
            raise ValueError(f'Unexpected manuscript source type: {name}')
        # The named archive may name the author in AUTHOR_FILE and nowhere else, so that the
        # anonymous archive is the same set of files with that one file replaced.
        if variant == 'arxiv' and name == AUTHOR_FILE:
            continue
        findings = anonymity_findings(data.decode('utf-8'))
        if findings:
            raise ValueError(f'Identity leak in source archive member {name}: {findings}')
    # Explicit figures have already passed path and PDF identity scans. Never include a
    # directory recursively: nearby material stays out.
    for name, asset in figures.items():
        files[name] = asset.read_bytes()
    verified = template_integrity(root)
    for name in (*VARIANT_ASSETS[variant], 'template/LICENSE.md'):
        if name in files:
            raise ValueError(f'Manuscript dependency shadows a template asset: {name}')
        files[name] = manuscript_asset(manuscript, name).read_bytes()
    allowed = set(VARIANT_ASSETS[variant]) | {'template/LICENSE.md'} | FIGURE_ASSETS
    if any(not name.endswith(('.tex', '.bib', '.bbl')) and name not in allowed for name in files):
        raise ValueError('Unexpected archive asset')
    return files, verified


def ancillary(root=ROOT):
    """The checked supplement under anc/, where arXiv lists ancillary files."""
    archive = root/SUPPLEMENT
    if not archive.is_file():
        raise ValueError(f'{SUPPLEMENT} is missing; run package_supplement.py first')
    files = {}
    with zipfile.ZipFile(archive) as supplement:
        for name in supplement.namelist():
            if not name.endswith('/'):
                files['anc/' + name] = supplement.read(name)
    files['anc/README.md'] = files['anc/README.md'].replace(
        b'# Anonymous supplementary material', b'# Supplementary material', 1)
    return files


def write_archive(output, files):
    output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(output, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compresslevel=9)
    with zipfile.ZipFile(output) as archive:
        if archive.testzip() is not None:
            raise ValueError('Archive CRC check failed')


def clean_extraction_build(output, variant):
    """Compile the extracted archive with pdflatex alone, as arXiv does, and compare the result
    with the built PDF page by page."""
    reference = [p.extract_text() or '' for p in PdfReader(ROOT/'build'/(VARIANTS[variant]+'.pdf')).pages]
    with tempfile.TemporaryDirectory() as work:
        with zipfile.ZipFile(output) as archive:
            archive.extractall(work)
        for _ in range(3):
            subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'main.tex'],
                           cwd=work, stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT, check=True)
        log = (Path(work)/'main.log').read_text(errors='replace')
        if re.search(r'undefined|Rerun to get', log):
            raise ValueError(f'{output.name} leaves undefined references')
        reader = PdfReader(Path(work)/'main.pdf')
        rebuilt = [p.extract_text() or '' for p in reader.pages]
        if [' '.join(t.split()) for t in rebuilt] != [' '.join(t.split()) for t in reference]:
            raise ValueError(f'{output.name} does not rebuild to the text of build/{VARIANTS[variant]}.pdf')
        if variant == 'icalp' and pdf_anonymity_findings(reader):
            raise ValueError(f'{output.name} rebuilds to a PDF that reveals the author')
        return {'status': 'PASS', 'compiler': 'pdflatex, three runs, no BibTeX', 'pages': len(rebuilt),
                'page_by_page_extracted_text_identical_to_build': True}, (Path(work)/'main.aux').read_text(errors='replace')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--no-ancillary', action='store_true',
                        help='leave the supplement out of the arXiv archive')
    args = parser.parse_args()
    for name, expected in PRESERVED_REFERENCE_PDFS.items():
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest() != expected:
            raise ValueError(f'Preserved author PDF was modified: {name}')
    archives, texts, members, verified = {}, {}, {}, None
    for variant in VARIANTS:
        files, verified = collect_source_files(variant=variant)
        extra = ancillary() if variant == 'arxiv' and not args.no_ancillary else {}
        members[variant] = files
        output = ROOT/'dist'/(VARIANTS[variant] + '_sources.zip')
        write_archive(output, {**files, **extra})
        rebuild, texts[variant] = clean_extraction_build(output, variant)
        archives[variant] = {
            'archive': str(output.relative_to(ROOT)),
            'archive_sha256': hashlib.sha256(output.read_bytes()).hexdigest(),
            'author': 'anonymous' if variant == 'icalp' else 'named',
            'pdf': f'build/{VARIANTS[variant]}.pdf',
            'pdf_sha256': hashlib.sha256((ROOT/'build'/(VARIANTS[variant]+'.pdf')).read_bytes()).hexdigest(),
            'files': {name: hashlib.sha256(data).hexdigest() for name, data in sorted(files.items())},
            'ancillary_files': {name: hashlib.sha256(data).hexdigest() for name, data in sorted(extra.items())},
            'clean_extraction_build': rebuild,
        }
    shared = set(members['icalp']) - set(CLASS_ASSETS)
    differing = sorted(name for name in shared if members['icalp'][name] != members['arxiv'].get(name))
    if shared != set(members['arxiv']) or differing != [AUTHOR_FILE]:
        raise ValueError(f'The two archives must differ in {AUTHOR_FILE} alone; they differ in {differing}')
    differences = build_differences(texts['icalp'], texts['arxiv'])
    if differences:
        raise ValueError(f'The rebuilt archives are not the same paper: {differences}')
    report = {
        'status': 'PACKAGED_LOCAL_CANDIDATES', 'entrypoint': 'main.tex',
        'target_venue': 'ICALP 2027 Track A',
        'archives': archives,
        'only_differing_source_file': AUTHOR_FILE,
        'rebuilt_archives_same_paper_except_frame': True,
        'verified_template_assets': verified,
        'bibliography_kind': 'BibTeX database, plainurl style and built main.bbl',
        'source_kind': SOURCE_KIND,
        'anonymous_identifier_scan_of_icalp_archive': 'PASS',
        'conference_submitted': False, 'posted_on_arxiv': False,
        'track_a_final_submission_compliance': 'PENDING_FINAL_CALL_VERIFICATION',
        'scope': 'Active TeX files, bibliography, built main.bbl, plainurl.bst and the template license, for ICALP also the unchanged LIPIcs class with its three PDFs; the arXiv archive also holds the supplement under anc/. No historical paper, author PDF, private repository records, logs or proof binaries.',
    }
    (ROOT/'checks/source_package.json').write_text(json.dumps(report, indent=2)+'\n')
    summary = {variant: {k: v for k, v in record.items() if k not in ('files', 'ancillary_files')}
               for variant, record in archives.items()}
    for variant in summary:
        summary[variant]['files'] = len(archives[variant]['files'])
        summary[variant]['ancillary_files'] = len(archives[variant]['ancillary_files'])
    print(json.dumps({'status': report['status'], **summary,
                      'only_differing_source_file': AUTHOR_FILE}, indent=2))


if __name__ == '__main__':
    main()
