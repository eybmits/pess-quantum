"""Mechanical STOC review-PDF checks, not scientific or submission approval.

Run after build_paper.py. --release also rejects visible drafting placeholders.
--compare checks byte identity against a supplied arXiv-processed/downloaded PDF.
No arXiv receipt, author declaration, human review or novelty result is inferred.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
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
normalized = [' '.join(t.split()) for t in texts]
all_text = '\n'.join(texts)
early = ' '.join(normalized[1:13])
check('letter_paper', all(abs(float(p.mediabox.width)-612)<.1 and
                         abs(float(p.mediabox.height)-792)<.1 for p in reader.pages),
      'Every page must be 612 x 792 PDF points.')
preamble = (ROOT/'manuscript/preamble.tex').read_text()
check('review_layout_source', r'\documentclass[11pt,letterpaper]{article}' in preamble
      and r'\usepackage[margin=1in' in preamble and 'twocolumn' not in preamble,
      'Source uses 11pt article, letterpaper, single column and one-inch body margins.')
check('dedicated_title_abstract_page', 'Abstract' in texts[0] and
      'Markus Baumann' in normalized[0] and '1 Introduction' in normalized[1],
      'Named title/abstract page precedes the first content page.')
check('complete_paper_editorial_target', len(reader.pages) <= 25,
      {'pages': len(reader.pages), 'maximum_pages': 25,
       'target_is_editorial_not_a_conference_rule': True})
check('title_metadata', reader.metadata.title ==
      'A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum', reader.metadata.title)
check('no_unresolved_references', '??' not in all_text,
      'No unresolved-reference markers in extracted PDF text.')
check('no_blank_pages', all(len(t.strip())>100 for t in texts),
      'Every page has substantive extracted text; visual inspection is separate.')
required = ['Technical overview', 'Internal comparison', 'FOCS 2026',
            'Algorithm 1', 'Proof of Theorem 1', 'Proof of Theorem 2']
check('first_twelve_content_pages', all(s in early for s in required),
      {s: s in early for s in required})
graphic_sources = []
for source in sorted((ROOT/'manuscript').glob('*.tex')):
    content = re.sub(r'(?m)(?<!\\)%.*$', '', source.read_text())
    if re.search(r'\\includegraphics|\\begin\{(?:figure\*?|tikzpicture|picture)\}', content):
        graphic_sources.append(source.name)
check('no_graphics', not graphic_sources,
      {'sources_with_graphics': graphic_sources,
       'scope': 'No graphics commands or figure/drawing environments in manuscript TeX; equations and tables are retained.'})
check('artifact_scope', '104' in all_text and '236' in all_text and
      '340' in all_text and 'complete quantum algorithm' in ' '.join(normalized),
      'Current and historical counts and an explicit algorithm-coverage boundary appear.')
check('ai_disclosure_and_references_last',
      all_text.rfind('AI methodologies') < all_text.rfind('References') and
      all_text.rfind('AI methodologies') > all_text.find('Optional proof artifact'),
      'The closing AI statement follows appendices and precedes the final references.')
abstract = (ROOT/'manuscript/abstract.tex').read_text()
abstract = re.sub(r'\$[^$]*\$', ' FORMULA ', abstract, flags=re.S)
abstract = re.sub(r'\\(?:begin|end)\{abstract\}', '', abstract)
word_count = len(abstract.split())
check('abstract_editorial_target', 0 < word_count <= 250,
      {'words_with_each_formula_counted_as_one': word_count,
       'maximum_words': 250,
       'target_is_editorial_not_a_conference_rule': True})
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
# Font embedding is verified separately from body-font-size source checks.
fonts = subprocess.run(['pdffonts', str(args.pdf)], capture_output=True, text=True, check=True)
rows = fonts.stdout.splitlines()[2:]
font_flags = [re.search(r'\s(yes|no)\s+(yes|no)\s+(yes|no)\s+\d+\s+\d+\s*$', r)
              for r in rows if r.strip()]
check('fonts_embedded', bool(font_flags) and all(m and m.group(1)=='yes' for m in font_flags),
      fonts.stdout.strip())
if args.compare:
    check('compared_pdf_byte_identity', args.pdf.read_bytes()==args.compare.read_bytes(),
          {'comparison_pdf': str(args.compare),
           'comparison_sha256': hashlib.sha256(args.compare.read_bytes()).hexdigest(),
           'receipt_and_version_identity_still_require_author_check': True})
report = {'status': 'PASS' if not errors else 'FAIL', 'errors': errors,
          'scope': 'Mechanical review-manuscript checks only; no scientific clearance, arXiv submission, receipt or conference acceptance.',
          'pdf': str(args.pdf.resolve().relative_to(ROOT)) if args.pdf.resolve().is_relative_to(ROOT) else str(args.pdf.resolve()), 'pdf_sha256': hashlib.sha256(args.pdf.read_bytes()).hexdigest(),
          'pages': len(reader.pages), 'release_placeholder_guard': args.release,
          'arxiv_pdf_comparison_performed': args.compare is not None, 'checks': checks}
args.report.parent.mkdir(parents=True, exist_ok=True)
args.report.write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='checks'}, indent=2))
raise SystemExit(bool(errors))
