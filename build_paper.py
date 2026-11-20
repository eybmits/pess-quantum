"""Build the paper twice from the same files and prove that the two PDFs are the same paper.

    build/PESS_ICALP.pdf   anonymous, for submission to ICALP 2027 Track A
    build/PESS_arXiv.pdf   with the author's name, for arXiv

Both builds compile copies of manuscript/ in build/icalp/ and build/arxiv/. The only file that
differs is author.tex: the ICALP build gets manuscript/author-anonymous.tex in its place. The
script fails on any LaTeX warning, on any identifying text in the ICALP sources or PDF, and if
the extracted text of the two PDFs differs on any page in anything but the author line.
"""
from pathlib import Path
import json
import re
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / 'checks'))
from document_utils import (AUTHOR_FILE, SOURCE_KIND, VARIANTS, build_differences,  # noqa: E402
                            pdf_anonymity_findings, source_anonymity_findings, variant_sources)
from pypdf import PdfReader  # noqa: E402

WARNINGS = r'^.*(?:Warning|Overfull|undefined|multiply-defined|destination with the same identifier).*$'
manuscript, build = root / 'manuscript', root / 'build'
build.mkdir(exist_ok=True)


def compile_variant(variant):
    """Compile one build in its own directory; return the page count and the Underfull notices."""
    stage = build / variant
    if stage.exists():
        shutil.rmtree(stage)
    stage.mkdir()
    for name, data in variant_sources(variant).items():
        (stage / name).write_bytes(data)
    for name in ('refs.bib', 'plainurl.bst'):
        shutil.copy(manuscript / name, stage / name)
    with (stage / 'console.log').open('w') as output:
        subprocess.run(['latexmk', '-pdf', '-interaction=nonstopmode', '-halt-on-error', 'main.tex'],
                       cwd=stage, stdout=output, stderr=subprocess.STDOUT, check=True)
    log = (stage / 'main.log').read_text(errors='replace')
    bad = re.findall(WARNINGS, log, re.M)
    bad.extend(re.findall(r'^.*(?:Warning--|error message|I couldn.t open).*$',
                          (stage / 'main.blg').read_text(errors='replace'), re.M))
    if bad:
        raise RuntimeError(VARIANTS[variant] + ':\n' + '\n'.join(bad))
    shutil.copy(stage / 'main.pdf', build / (VARIANTS[variant] + '.pdf'))
    return re.findall(r'^.*Underfull.*$', log, re.M)


leaks = source_anonymity_findings()
if leaks:
    raise RuntimeError(f'Only {AUTHOR_FILE} may name the author; found {leaks}')
notices = {variant: compile_variant(variant) for variant in VARIANTS}
readers = {variant: PdfReader(build / (name + '.pdf')) for variant, name in VARIANTS.items()}
texts = {variant: [page.extract_text() or '' for page in reader.pages] for variant, reader in readers.items()}
findings = pdf_anonymity_findings(readers['icalp'])
if findings:
    raise RuntimeError(f'The ICALP PDF reveals: {findings}')
differences = build_differences(texts['icalp'], texts['arxiv'])
if differences:
    raise RuntimeError('The two builds are not the same paper:\n' + '\n'.join(differences))
if not pdf_anonymity_findings(readers['arxiv']):
    raise RuntimeError('The arXiv PDF does not name the author')

report = {
    name: {
        'pdf': f'build/{name}.pdf',
        'pages': len(readers[variant].pages),
        'author': 'anonymous' if variant == 'icalp' else 'named',
        'latex_warnings': [],
        'layout_notices': notices[variant],
        'compiled': True,
    } for variant, name in VARIANTS.items()
}


def page_description(page):
    """A page's drawing instructions, with the internal names of fonts replaced by the fonts."""
    fonts = page['/Resources'].get('/Font', {})
    names = {key: str(value.get_object()['/BaseFont']) for key, value in fonts.items()}
    data = page.get_contents().get_data().decode('latin1')
    return re.sub(r'/F\d+', lambda match: names.get(match.group(0), match.group(0)), data)


# Recorded, not enforced: beyond the title page the two PDFs should draw every page with the
# same instructions. The text comparison above is the test that fails the build.
later_pages = list(zip(readers['icalp'].pages, readers['arxiv'].pages))[1:]
same_drawing = sum(page_description(a) == page_description(b) for a, b in later_pages)
report['same_paper'] = {
    'page_by_page_extracted_text_identical_except_author_line': True,
    'white_space_of_the_text_extraction_ignored': True,
    'pages_after_the_title_page_with_identical_drawing_instructions': f'{same_drawing} of {len(later_pages)}',
    'only_differing_source_file': AUTHOR_FILE,
    'anonymous_identifier_scan_of_icalp_sources_and_pdf': 'PASS',
}
report['source_kind'] = SOURCE_KIND
report['target_venue'] = 'ICALP 2027 Track A'
report['final_track_a_compliance_verified'] = False
(build / 'document_build.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
