"""Package the anonymous ICALP preparation draft and exact runtime dependencies.

This creates a local source candidate, not a conference submission or a claim
that the final Track A call has been checked. The archive excludes private
repository material and preserved author PDFs, even though those remain in Git.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import zipfile
from document_utils import (ROOT, SUPPLIED_PDF_SHA256, SUPPLIED_PDF_PATH,
                            PRESERVED_REFERENCE_PDFS, current_sources,
                            manuscript_asset, anonymity_findings,
                            template_integrity, TEMPLATE_ASSETS,
                            FIGURE_ASSETS, figure_dependencies)


def collect_source_files(root=ROOT):
    root = root.resolve()
    manuscript = root/'manuscript'
    entry = (manuscript/'PESS_Complete_Paper.tex').resolve()
    files = {}
    uses_bibtex = False
    sources = current_sources(root)
    figures = figure_dependencies(sources, root)
    for path, content in sources.items():
        name = 'main.tex' if path == entry else path.relative_to(manuscript).as_posix()
        files[name] = path.read_bytes()
        if re.search(r'\\(?:externaldocument|includeonly|InputIfFileExists|inputminted|includepdf)\b', content):
            raise ValueError(f'Unsupported external dependency command: {name}')
        for bib in re.findall(r'\\bibliography\{([^}]+)\}', content):
            uses_bibtex = True
            for stem in bib.split(','):
                asset = manuscript_asset(manuscript, stem.strip()+'.bib')
                files[asset.relative_to(manuscript).as_posix()] = asset.read_bytes()
    if not uses_bibtex:
        raise ValueError('The LIPIcs source profile requires a BibTeX database and plainurl.')
    bbl = root/'build/PESS_Complete_Paper.bbl'
    if not bbl.is_file():
        raise ValueError('Build the complete paper with BibTeX before packaging.')
    files['main.bbl'] = bbl.read_bytes()
    if sum(b'\\documentclass' in data for n, data in files.items() if n.endswith('.tex')) != 1:
        raise ValueError('Expected exactly one documentclass in the active TeX tree.')
    for name, data in files.items():
        if not name.endswith(('.tex', '.bib', '.bbl')):
            raise ValueError(f'Unexpected manuscript source type: {name}')
        findings = anonymity_findings(data.decode('utf-8'))
        if findings:
            raise ValueError(f'Identity leak in source archive member {name}: {findings}')
    # Explicit selected-version figures have already passed path and PDF identity
    # scans. Never include a directory recursively: nearby material stays out.
    for name, asset in figures.items():
        files[name] = asset.read_bytes()
    verified = template_integrity(root)
    for name in (*TEMPLATE_ASSETS, 'template/LICENSE.md'):
        if name in files:
            raise ValueError(f'Manuscript dependency shadows a template asset: {name}')
        files[name] = manuscript_asset(manuscript, name).read_bytes()
    allowed = set(TEMPLATE_ASSETS) | {'template/LICENSE.md'} | FIGURE_ASSETS
    if any(not name.endswith(('.tex', '.bib', '.bbl')) and name not in allowed for name in files):
        raise ValueError('Unexpected archive asset')
    return files, verified


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT/'dist/PESS_ICALP_sources.zip')
    args = parser.parse_args()
    files, verified = collect_source_files()
    pdf = ROOT/'build/PESS_Complete_Paper.pdf'
    if not pdf.is_file():
        raise ValueError('Build the current article before packaging.')
    for name, expected in PRESERVED_REFERENCE_PDFS.items():
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest() != expected:
            raise ValueError(f'Preserved author PDF was modified: {name}')
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(args.output, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compresslevel=9)
    with zipfile.ZipFile(args.output) as archive:
        if archive.testzip() is not None:
            raise ValueError('Archive CRC check failed')
    report = {
        'status': 'PACKAGED_LOCAL_CANDIDATE', 'entrypoint': 'main.tex',
        'target_venue': 'ICALP 2027 Track A',
        'archive': str(args.output.resolve().relative_to(ROOT)) if args.output.resolve().is_relative_to(ROOT) else str(args.output.resolve()),
        'archive_sha256': hashlib.sha256(args.output.read_bytes()).hexdigest(),
        'files': {name: hashlib.sha256(data).hexdigest() for name, data in sorted(files.items())},
        'verified_template_assets': verified,
        'bibliography_kind': 'BibTeX database, plainurl style and built main.bbl',
        'source_kind': 'Anonymous LIPIcs framing revision developed from the selected 19-page author ICALP PDF; adds solver transfer and published-ingredients corollaries.',
        'preserved_reference_pdf': SUPPLIED_PDF_PATH,
        'preserved_reference_pdf_sha256': SUPPLIED_PDF_SHA256,
        'local_review_pdf_sha256': hashlib.sha256(pdf.read_bytes()).hexdigest(),
        'active_source_bibliography_and_figure_identifier_scan': 'PASS',
        'included_figure_assets': sorted(set(files) & FIGURE_ASSETS),
        'conference_submitted': False,
        'track_a_final_submission_compliance': 'PENDING_FINAL_CALL_VERIFICATION',
        'supplied_pdf_byte_identity_claimed': False,
        'scope': 'Active TeX/bibliography plus three explicitly allowlisted figure PDFs, official template assets and license. No historical paper, author PDF, private repository records, logs or proof binaries.',
    }
    (ROOT/'checks/source_package.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k not in ('files', 'verified_template_assets')}, indent=2))


if __name__ == '__main__':
    main()
