"""Mechanical review-PDF checks, not scientific or submission approval.

Run after build_paper.py. --release also rejects visible drafting placeholders.
--compare checks byte identity against an explicitly supplied comparison PDF.
The preserved author PDF is provenance; the current reconstruction restores the earlier title and uses anonymous LIPIcs typography.
No arXiv receipt, author declaration, human review or novelty result is inferred.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
from pypdf import PdfReader
from document_utils import (ROOT, TITLE, SOURCE_KIND, SUPPLIED_PDF_PAGES, SUPPLIED_PDF_SHA256, SUPPLIED_PDF_PATH,
                            PRESERVED_REFERENCE_PDFS, SECTION_TITLES,
                            abstract_word_count, current_sources, normalized, EDITORIAL_MAX_PAGES,
                            EDITORIAL_MAX_MAIN_PAGES, EDITORIAL_MAX_REVIEW_PAGES,
                            EDITORIAL_MAX_ABSTRACT_WORDS, APPENDIX_TITLES, FIGURE_ASSETS,
                            figure_dependencies,
                            pdf_anonymity_findings,
                            anonymity_findings, main_text_page_count, main_section_positions, layout_findings,
                            template_integrity)

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--pdf', type=Path, default=ROOT/'build/PESS_Complete_Paper.pdf')
parser.add_argument('--compare', type=Path)
parser.add_argument('--release', action='store_true')
parser.add_argument('--report', type=Path, default=ROOT/'checks/submission_preflight.json')
args = parser.parse_args()
checks = {}
errors = []


def check(name, passed, detail):
    checks[name] = {'passed': bool(passed), 'detail': detail}
    if not passed:
        errors.append(name)


reader = PdfReader(args.pdf)
texts = [p.extract_text() or '' for p in reader.pages]
pages = [normalized(t) for t in texts]
all_text = '\n'.join(texts)
text = normalized(all_text)
check('a4_paper', all(abs(float(p.mediabox.width)-595.276)<.1 and
                     abs(float(p.mediabox.height)-841.89)<.1 for p in reader.pages),
      'Every page must have native A4 dimensions.')
sources = current_sources()
layout_errors = layout_findings(sources)
check('official_lipics_layout_source', not layout_errors, layout_errors)
try:
    verified_template = template_integrity()
    check('upstream_template_assets', True, verified_template)
except (OSError, ValueError, KeyError) as error:
    check('upstream_template_assets', False, str(error))
check('dedicated_title_abstract_page', len(pages) > 1 and 'Abstract' in pages[0] and
      SECTION_TITLES[0] not in pages[0] and SECTION_TITLES[0] in pages[1],
      'Anonymous title/abstract page precedes the first content page; provisional submission profile.')
leaks = pdf_anonymity_findings(reader)
check('anonymous_pdf_text_metadata_and_links', not leaks, leaks)
source_leaks = {str(path.relative_to(ROOT/'manuscript')): anonymity_findings(path.read_text())
                for path in sources if anonymity_findings(path.read_text())}
check('anonymous_active_tex', not source_leaks, source_leaks)
page_counts = main_text_page_count(texts)
check('complete_paper_editorial_target', 2 < len(reader.pages) <= EDITORIAL_MAX_PAGES,
      {'pages': len(reader.pages), 'maximum_pages': EDITORIAL_MAX_PAGES,
       'target_is_editorial_not_a_confirmed_track_a_rule': True})
check('main_text_editorial_target', page_counts['main_text_pages'] is not None and
      0 < page_counts['main_text_pages'] <= EDITORIAL_MAX_MAIN_PAGES,
      {**page_counts, 'maximum_main_text_pages': EDITORIAL_MAX_MAIN_PAGES,
       'target_is_editorial_not_a_confirmed_track_a_rule': True})
check('review_section_editorial_target',
      page_counts['review_pages_including_title_and_references'] is not None and
      page_counts['review_pages_including_title_and_references'] <= EDITORIAL_MAX_REVIEW_PAGES,
      {**page_counts, 'maximum_review_pages': EDITORIAL_MAX_REVIEW_PAGES})
check('selected_version_technical_appendices',
      all(title in text for title in APPENDIX_TITLES) and
      bool(APPENDIX_TITLES) == any(r'\appendix' in source for source in sources.values()),
      {'appendix_titles': APPENDIX_TITLES, 'expected_count': len(APPENDIX_TITLES)})
check('title_metadata', reader.metadata.title == TITLE, reader.metadata.title)
check('no_unresolved_references', '??' not in all_text,
      'No unresolved-reference markers in extracted PDF text.')
check('no_blank_pages', all(len(t.strip())>100 for t in texts),
      'Every page has substantive extracted text; visual inspection is separate.')
positions = main_section_positions(all_text)
check('complete_seven_section_story', all(p >= 0 for p in positions) and
      positions == sorted(positions), {s: s in text for s in SECTION_TITLES})
anchors = ['Theorem 1', 'Theorem 2', 'Lemma 3', 'Lemma 4', 'Lemma 5',
           'Lemma 6', 'Lemma 7', 'Lemma 8', 'Lemma 9', 'Corollary 10', 'Corollary 11', 'Completion of the proof of Theorem 1', 'Formal verification']
check('theorem_and_proof_anchors', all(s in text for s in anchors),
      {s: s in text for s in anchors})
sources = current_sources()
try:
    figures = figure_dependencies(sources)
    check('allowlisted_anonymous_figures', set(figures) == FIGURE_ASSETS,
          {'included': sorted(figures), 'allowed': sorted(FIGURE_ASSETS),
           'figure_pdf_text_metadata_and_links': 'PASS'})
except (OSError, ValueError) as error:
    check('allowlisted_anonymous_figures', False, str(error))
check('selected_quarter_exponent_and_model', ('quarter-exponent' in text or 'quarter exponent' in text) and 'Fourier' in all_text and
      'polynomial active quantum workspace' in text,
      'Selected English full paper: quarter exponent, Fourier sampling and fixed coherent-read tables.')
ai_pos, references_pos = all_text.rfind('AI methodology'), all_text.rfind('References')
check('ai_disclosure_before_references', ai_pos > positions[-1] and references_pos > ai_pos,
      'The closing AI disclosure follows Section 7 and precedes the references.')
word_count = abstract_word_count()
check('abstract_editorial_target', 0 < word_count <= EDITORIAL_MAX_ABSTRACT_WORDS,
      {'words_with_each_formula_counted_as_one': word_count, 'maximum_words': EDITORIAL_MAX_ABSTRACT_WORDS,
       'target_is_editorial_not_a_conference_rule': True})
supplied = ROOT/SUPPLIED_PDF_PATH
check('author_supplied_pdf_preserved', supplied.is_file() and
      hashlib.sha256(supplied.read_bytes()).hexdigest() == SUPPLIED_PDF_SHA256,
      {'path': str(supplied.relative_to(ROOT)), 'expected_sha256': SUPPLIED_PDF_SHA256,
       'restored_title_and_anonymous_lipics_layout': True,
       'supplied_pdf_content_equivalence_claimed': False})
check('historical_reference_pdfs_preserved',
      all((ROOT/name).is_file() and hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == expected
          for name, expected in PRESERVED_REFERENCE_PDFS.items()),
      PRESERVED_REFERENCE_PDFS)
visible_placeholders = re.findall(r'\b(?:TODO|FIXME|TBD|PLACEHOLDER)\b', all_text)
if args.release:
    check('no_visible_drafting_placeholders', not visible_placeholders, visible_placeholders)
log = args.pdf.with_suffix('.log')
if log.exists():
    bad = re.findall(r'^.*(?:Warning|Overfull|undefined|multiply-defined).*$',
                     log.read_text(errors='replace'), re.M)
    check('latex_log_clean', not bad, bad)
else:
    checks['latex_log_clean'] = {'passed': None, 'detail': 'No adjacent log; PDF-only check.'}
fonts = subprocess.run(['pdffonts', str(args.pdf)], capture_output=True, text=True, check=True)
rows = fonts.stdout.splitlines()[2:]
font_flags = [re.search(r'\s(yes|no)\s+(yes|no)\s+(yes|no)\s+\d+\s+\d+\s*$', row)
              for row in rows if row.strip()]
check('fonts_embedded', bool(font_flags) and all(m and m.group(1)=='yes' for m in font_flags),
      fonts.stdout.strip())
if args.compare:
    check('compared_pdf_byte_identity', args.pdf.read_bytes()==args.compare.read_bytes(),
          {'comparison_pdf': str(args.compare),
           'comparison_sha256': hashlib.sha256(args.compare.read_bytes()).hexdigest(),
           'receipt_and_version_identity_still_require_author_check': True})
report = {'status': 'PASS' if not errors else 'FAIL', 'errors': errors,
          'scope': 'Mechanical anonymous LIPIcs preparation checks only; not scientific clearance, final ICALP Track A rules compliance, submission or acceptance.',
          'pdf': str(args.pdf.resolve().relative_to(ROOT)) if args.pdf.resolve().is_relative_to(ROOT) else str(args.pdf.resolve()),
          'pdf_sha256': hashlib.sha256(args.pdf.read_bytes()).hexdigest(),
          'pages': len(reader.pages), **page_counts,
          'target_venue': 'ICALP 2027 Track A',
          'source_kind': SOURCE_KIND,
          'conference_submitted': False,
          'track_a_final_submission_compliance': 'PENDING_FINAL_CALL_VERIFICATION',
          'release_placeholder_guard': args.release,
          'explicit_pdf_comparison_performed': args.compare is not None, 'checks': checks}
args.report.parent.mkdir(parents=True, exist_ok=True)
args.report.write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='checks'}, indent=2))
raise SystemExit(bool(errors))
