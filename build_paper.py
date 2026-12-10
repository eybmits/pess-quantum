"""Build the paper twice from the same files.

    build/PESS_ICALP.pdf   anonymous, in the official LIPIcs class, for ICALP 2027 Track A
    build/PESS_arXiv.pdf   with the author's name, in the article class, for arXiv

Both builds compile copies of manuscript/ in build/icalp/ and build/arxiv/. The only file that
differs is the frame (class and front matter): the ICALP build gets manuscript/frame-icalp.tex
in place of frame.tex. The script fails on any LaTeX warning, on any identifying text in the
ICALP sources or PDF, and if a label or a citation has a different number in the two builds.
"""
from pathlib import Path
import json
import re
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / 'checks'))
from document_utils import (AUTHOR_FILE, SOURCE_KIND, VARIANTS, VARIANT_ASSETS, build_differences,  # noqa: E402
                            built_aux, pdf_anonymity_findings, source_anonymity_findings, template_integrity,
                            variant_sources)
from pypdf import PdfReader  # noqa: E402
from build_supplement import build_lean_archive

WARNINGS = r'^.*(?:Warning|Overfull|undefined|multiply-defined|destination with the same identifier).*$'
manuscript, build = root / 'manuscript', root / 'build'
build.mkdir(exist_ok=True)


def compile_variant(variant, lean_archive):
    """Compile one build in its own directory; return the page count and the Underfull notices."""
    stage = build / variant
    if stage.exists():
        shutil.rmtree(stage)
    stage.mkdir()
    for name, data in variant_sources(variant).items():
        (stage / name).write_bytes(data)
    for name in ('refs.bib', *VARIANT_ASSETS[variant]):
        shutil.copy(manuscript / name, stage / name)
    shutil.copy(lean_archive, stage / lean_archive.name)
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


template_integrity()
leaks = source_anonymity_findings()
if leaks:
    raise RuntimeError(f'Only {AUTHOR_FILE} may name the author; found {leaks}')
lean_archive = build_lean_archive()
notices = {variant: compile_variant(variant, lean_archive) for variant in VARIANTS}
readers = {variant: PdfReader(build / (name + '.pdf')) for variant, name in VARIANTS.items()}
for variant, reader in readers.items():
    if list(reader.attachments) != [lean_archive.name] or reader.attachments[lean_archive.name] != [lean_archive.read_bytes()]:
        raise RuntimeError(f'{variant}: missing or changed Lean attachment')
findings = pdf_anonymity_findings(readers['icalp'])
if findings:
    raise RuntimeError(f'The ICALP PDF reveals: {findings}')
differences = build_differences(built_aux('icalp'), built_aux('arxiv'))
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

report['same_paper'] = {
    'same_sources_except_frame': True,
    'same_numbers_for_every_label_and_citation': True,
    'only_differing_source_file': AUTHOR_FILE,
    'anonymous_identifier_scan_of_icalp_sources_and_pdf': 'PASS',
}
report['source_kind'] = SOURCE_KIND
report['target_venue'] = 'ICALP 2027 Track A'
report['final_track_a_compliance_verified'] = False
(build / 'document_build.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
