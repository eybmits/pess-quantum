"""Check document completeness and provenance, not mathematical correctness."""
import hashlib
import json
import re
from pypdf import PdfReader
from document_utils import (ROOT, TITLE, SUPPLIED_PDF_SHA256, SECTION_TITLES,
                            abstract_word_count, current_sources, normalized,
                            EDITORIAL_MAX_PAGES, EDITORIAL_MAX_MAIN_PAGES,
                            EDITORIAL_MAX_REVIEW_PAGES, APPENDIX_TITLES,
                            pdf_anonymity_findings, main_text_page_count)

pdf = ROOT / 'build/PESS_Complete_Paper.pdf'
reader = PdfReader(pdf)
texts = [page.extract_text() or '' for page in reader.pages]
text = normalized('\n'.join(texts))
words = abstract_word_count()
assert 0 < words <= 250, ('abstract words, formulas counted as one', words)
assert 2 < len(reader.pages) <= EDITORIAL_MAX_PAGES, ('current editorial target', len(reader.pages))
assert reader.metadata.title == TITLE, reader.metadata.title
assert all(len(page.strip()) > 100 for page in texts), 'Blank or nearly blank page'
assert '??' not in text, 'Unresolved reference in PDF'
assert not re.search(r'\b(?:TODO|FIXME|TBD|PLACEHOLDER)\b', text), 'Visible draft placeholder'
assert all(abs(float(p.mediabox.width) - 595.276) < .1 and
           abs(float(p.mediabox.height) - 841.89) < .1 for p in reader.pages), 'A4 required'
assert 'Abstract' in texts[0]
assert not pdf_anonymity_findings(reader), pdf_anonymity_findings(reader)
page_counts = main_text_page_count(texts)
assert page_counts['main_text_pages'] is not None, 'Reference boundary not detected'
assert 0 < page_counts['main_text_pages'] <= EDITORIAL_MAX_MAIN_PAGES, page_counts
assert page_counts['review_pages_including_title_and_references'] is not None, 'Appendix missing'
assert page_counts['review_pages_including_title_and_references'] <= EDITORIAL_MAX_REVIEW_PAGES, page_counts
appendix_positions = [text.find(title) for title in APPENDIX_TITLES]
assert min(appendix_positions) > text.rfind('References'), 'Appendices must follow references'
assert appendix_positions == sorted(appendix_positions), 'Appendix order'
assert SECTION_TITLES[0] not in texts[0], 'Title and abstract must occupy their own page'
assert SECTION_TITLES[0] in normalized(texts[1]), 'Main text must start on page 2'
positions = [text.find(title) for title in SECTION_TITLES]
assert all(p >= 0 for p in positions) and positions == sorted(positions), 'Missing or reordered main section'
for anchor in ('Theorem 1', 'Theorem 2', 'Lemma 3', 'Lemma 4', 'Lemma 5', 'Lemma 6',
               'Proof of Theorem 1', 'AI methodology', 'References'):
    assert anchor in text, ('missing content anchor', anchor)
assert text.rfind('AI methodology') < text.rfind('References'), 'Final disclosure/reference order'
assert '0.262777' not in text, 'Obsolete secondary headline result'

supplied = ROOT / 'reference/PESS_STOC_accessible.pdf'
supplied_hash = hashlib.sha256(supplied.read_bytes()).hexdigest()
assert supplied_hash == SUPPLIED_PDF_SHA256, 'Author-supplied reference PDF was changed'
assert len(PdfReader(supplied).pages) == 12
sources = current_sources()
labels = sorted({label for source in sources.values()
                 for label in re.findall(r'\\label\{([^}]+)\}', source)})
report = {
    'PESS_Complete_Paper': {
        'pages': len(reader.pages), 'unresolved_references': False,
        'blank_pages': False, 'paper_size': 'A4', 'anonymous_identifier_scan': 'PASS',
        **page_counts,
        'editorial_max_pages': EDITORIAL_MAX_PAGES,
        'editorial_max_main_text_pages': EDITORIAL_MAX_MAIN_PAGES,
        'editorial_max_review_pages': EDITORIAL_MAX_REVIEW_PAGES,
        'four_technical_appendices': True,
        'track_a_final_submission_compliance': 'PENDING_FINAL_CALL_VERIFICATION',
        'dedicated_title_abstract_page': True, 'seven_sections_present_in_order': True,
        'headline_and_four_lemma_anchors_present': True,
        'source_kind': 'Anonymous LIPIcs preparation draft, revised from the reconstructed author PDF.',
    },
    'abstract_words_formula_as_one': words,
    'manuscript_labels': labels,
    'supplied_pdf': {'path': str(supplied.relative_to(ROOT)), 'sha256': supplied_hash,
                     'pages': 12, 'original_bytes_preserved': True},
    'scope': 'Mechanical artifact checks; not proof verification, text equivalence, or novelty review.',
}
(ROOT / 'checks/document_checks.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k != 'manuscript_labels'}, indent=2))
