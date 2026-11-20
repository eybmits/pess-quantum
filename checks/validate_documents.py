"""Check that both builds are complete and are the same paper; not a check of the mathematics."""
import hashlib
import json
import re
from pypdf import PdfReader
from document_utils import (ROOT, TITLE, SOURCE_KIND, SUPPLIED_PDF_PAGES, SUPPLIED_PDF_SHA256, SUPPLIED_PDF_PATH,
                            PRESERVED_REFERENCE_PDFS, SECTION_TITLES, APPENDIX_TITLES, CONTENT_ANCHORS,
                            EDITORIAL_MAX_PAGES, EDITORIAL_MAX_ABSTRACT_WORDS, FIGURE_ASSETS,
                            INLINE_FIGURE_SOURCES, VARIANTS, AUTHOR_FILE,
                            abstract_word_count, build_differences, current_sources, figure_dependencies,
                            main_section_positions, normalized, page_layout, pdf_anonymity_findings,
                            source_anonymity_findings)

readers = {variant: PdfReader(ROOT / 'build' / (name + '.pdf')) for variant, name in VARIANTS.items()}
pages = {variant: [page.extract_text() or '' for page in reader.pages] for variant, reader in readers.items()}
words = abstract_word_count()
assert 0 < words <= EDITORIAL_MAX_ABSTRACT_WORDS, ('abstract words, formulas counted as one', words)

# The two builds are the same paper: same pages, same text, one author line apart.
differences = build_differences(pages['icalp'], pages['arxiv'])
assert not differences, differences
assert not pdf_anonymity_findings(readers['icalp']), pdf_anonymity_findings(readers['icalp'])
assert 'author_name' in pdf_anonymity_findings(readers['arxiv']), 'The arXiv build must name the author'
assert not source_anonymity_findings(), source_anonymity_findings()

for variant, reader in readers.items():
    texts = pages[variant]
    text = normalized('\n'.join(texts))
    assert 2 < len(reader.pages) <= EDITORIAL_MAX_PAGES, ('current editorial target', len(reader.pages))
    assert reader.metadata.title == TITLE, reader.metadata.title
    assert all(len(page.strip()) > 100 for page in texts), 'Blank or nearly blank page'
    assert '??' not in text, 'Unresolved reference in PDF'
    assert not re.search(r'\b(?:TODO|FIXME|TBD|PLACEHOLDER)\b', text), 'Visible draft placeholder'
    assert all(abs(float(p.mediabox.width) - 595.276) < .1 and
               abs(float(p.mediabox.height) - 841.89) < .1 for p in reader.pages), 'A4 required'
    # The call asks for a title page with title and abstract; the text starts on page 2.
    assert 'Abstract' in texts[0] and SECTION_TITLES[0] not in texts[0], 'Page 1 must hold title and abstract only'
    assert SECTION_TITLES[0] in normalized(texts[1]), 'The introduction must start on page 2'
    positions = main_section_positions('\n'.join(texts))
    assert all(p >= 0 for p in positions) and positions == sorted(positions), 'Missing or reordered section'
    assert all(title in text for title in APPENDIX_TITLES), 'Missing appendix'
    for anchor in (*CONTENT_ANCHORS, 'References'):
        assert anchor in text, ('missing content anchor', anchor)
    assert text.rfind('Details on the use of AI tools') > text.find('References'), 'The detailed AI disclosure is the last appendix'
    assert any('Declaration on the use of AI tools' in normalized(t) for t in texts[1:4]), 'The AI declaration belongs on the first pages'
    assert 'QRACM' in text and 'Fourier' in text and 'polynomially many qubits' in text, 'Missing method or resource statement'

layout = page_layout(pages['icalp'])
assert all(layout['section_start_pages'].values()) and all(layout['appendix_start_pages'].values()), layout
assert layout['references_start_page'], 'Reference list not found'
assert layout['section_start_pages']['Preliminaries'] <= layout['pages_read_for_sure'][1], \
    'The introduction and the techniques must lie on the pages that are read for sure'

supplied = ROOT / SUPPLIED_PDF_PATH
supplied_hash = hashlib.sha256(supplied.read_bytes()).hexdigest()
assert supplied_hash == SUPPLIED_PDF_SHA256, 'Author-supplied reference PDF was changed'
assert len(PdfReader(supplied).pages) == SUPPLIED_PDF_PAGES
for name, expected in PRESERVED_REFERENCE_PDFS.items():
    assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected, ('Preserved reference changed', name)
sources = current_sources()
figures = figure_dependencies(sources)
assert set(figures) == FIGURE_ASSETS, 'Figure dependencies differ'
labels = sorted({label for source in sources.values()
                 for label in re.findall(r'\\label\{([^}]+)\}', source)})
report = {
    'builds': {name: {'pdf': f'build/{name}.pdf', 'pages': len(readers[variant].pages),
                      'author': 'anonymous' if variant == 'icalp' else 'named'}
               for variant, name in VARIANTS.items()},
    'same_paper': {'page_by_page_extracted_text_identical_except_author_line': True,
                   'only_differing_source_file': AUTHOR_FILE,
                   'anonymous_identifier_scan_of_icalp_sources_and_pdf': 'PASS'},
    'layout': layout,
    'unresolved_references': False, 'blank_pages': False, 'paper_size': 'A4',
    'editorial_max_pages': EDITORIAL_MAX_PAGES,
    'sections': len(SECTION_TITLES), 'appendices': len(APPENDIX_TITLES),
    'track_a_final_submission_compliance': 'PENDING_FINAL_CALL_VERIFICATION',
    'allowlisted_figure_assets': sorted(figures),
    'inline_figure_sources': sorted(INLINE_FIGURE_SOURCES),
    'source_kind': SOURCE_KIND,
    'abstract_words_formula_as_one': words,
    'manuscript_labels': labels,
    'supplied_pdf': {'path': str(supplied.relative_to(ROOT)), 'sha256': supplied_hash,
                     'pages': SUPPLIED_PDF_PAGES, 'original_bytes_preserved': True},
    'preserved_reference_pdfs': PRESERVED_REFERENCE_PDFS,
    'scope': 'Mechanical artifact checks; not proof verification or novelty review.',
}
(ROOT / 'checks/document_checks.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k not in ('manuscript_labels', 'preserved_reference_pdfs')}, indent=2))
