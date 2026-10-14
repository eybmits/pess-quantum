"""Shared mechanical checks for the anonymous ICALP preparation draft."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TITLE = 'Breaking the 2^(n/3) Barrier for Pigeonhole Equal Subset Sum with Quantum Walks'
SUPPLIED_PDF_PATH = 'reference/PESS_ICALP_submission.pdf'
SUPPLIED_PDF_SHA256 = 'e852d9c9dd4bea071ca6f26b66c182e825398a55c59f1d1faacb08c7ab63d618'
PRESERVED_REFERENCE_PDFS = {
    SUPPLIED_PDF_PATH: SUPPLIED_PDF_SHA256,
    'reference/PESS_STOC_accessible.pdf': '4ae422a5276a479cd1f26098e5f9fa34f3ce2d5acb6564dd6fe1c8520668c558',
}
EDITORIAL_MAX_PAGES = 19
EDITORIAL_MAX_REVIEW_PAGES = 15
EDITORIAL_MAX_MAIN_PAGES = 13
EDITORIAL_MAX_ABSTRACT_WORDS = 250
APPENDIX_TITLES = (
    'The structural reduction, including incorrect guesses',
    'Coherent access and fixed budgets',
)
FIGURE_ASSETS = frozenset({'figures/balance.pdf', 'figures/bins.pdf', 'figures/digits.pdf'})
LIPICS_RELEASE = 'v2021.1.3'
TEMPLATE_ASSETS = ('lipics-v2021.cls', 'plainurl.bst', 'cc-by.pdf',
                   'lipics-logo-bw.pdf', 'orcid.pdf')
SECTION_TITLES = (
    'Introduction',
    'The algorithm',
    'Collision search in a list with many repeats',
    'Hash bins that are both small and useful',
    'Proof of Theorem 5',
    'Consequences of the excess theorem',
)


def uncomment(source):
    return re.sub(r'(?m)(?<!\\)%.*$', '', source)


def manuscript_asset(manuscript, name):
    """Resolve a dependency while refusing absolute paths and source-tree escapes."""
    if Path(name).is_absolute():
        raise ValueError(f'Absolute manuscript dependency: {name}')
    asset = (manuscript / name).resolve()
    if not asset.is_relative_to(manuscript.resolve()):
        raise ValueError(f'Manuscript dependency escapes its source directory: {name}')
    return asset


def current_sources(root=ROOT):
    """Read only the entry point's input tree, excluding historical documents."""
    manuscript = root / 'manuscript'
    sources = {}

    def visit(path):
        path = path.resolve()
        if path in sources:
            return
        if not path.is_relative_to(manuscript.resolve()):
            raise ValueError(f'Manuscript input escapes its source directory: {path}')
        sources[path] = uncomment(path.read_text())
        for stem in re.findall(r'\\(?:input|include)\{([^}]+)\}', sources[path]):
            visit(manuscript_asset(manuscript, stem if stem.endswith('.tex') else stem + '.tex'))

    visit(manuscript / 'PESS_Complete_Paper.tex')
    return sources


def anonymity_findings(content):
    """Known author identifiers and contact/link leaks, including TeX-escaped text.

    This mechanical guard complements visual inspection; it cannot establish
    that every indirect clue to authorship has been removed.
    """
    content = content.replace(r'\_', '_').replace(r'\%', '%')
    patterns = {
        'author_name': r'\b(?:Markus|Baumann)\b',
        'affiliation': r'\bLMU\b|Ludwig[\s~{}\\-]*Maximilians|ifi\.lmu\.de',
        'account_or_private_repository': r'eybmits|pess-quantum',
        'email_address': r'[\w.+-]+@[\w.-]+\.[A-Za-z]{2,}',
        'local_user_path': r'/Users/[^\s{}]+|/home/[^\s{}]+',
    }
    return [name for name, pattern in patterns.items() if re.search(pattern, content, re.I)]


def pdf_anonymity_findings(reader):
    content = '\n'.join(page.extract_text() or '' for page in reader.pages)
    content += '\n' + str(reader.metadata or {})
    for page in reader.pages:
        for ref in page.get('/Annots', []):
            annotation = ref.get_object()
            action = annotation.get('/A')
            if action:
                content += '\n' + str(action.get_object().get('/URI', ''))
    return anonymity_findings(content)


def figure_dependencies(sources, root=ROOT):
    """Collect the selected version's explicit PDF figures; reject other graphics.

    Resolving paths first preserves the ordinary input-tree escape protection,
    including for symlinks. Figure source documents are not runtime inputs.
    """
    from pypdf import PdfReader
    manuscript = root / 'manuscript'
    figures = {}
    pattern = r'\\includegraphics\*?(?:\[[^]]*\])?\{([^}]+)\}'
    for path, content in sources.items():
        if re.search(r'\\begin\{(?:tikzpicture|picture)\}', content):
            raise ValueError(f'Unapproved inline drawing in active manuscript: {path.name}')
        matches = re.findall(pattern, content)
        if len(matches) != len(re.findall(r'\\includegraphics\b', content)):
            raise ValueError(f'Unsupported graphics dependency syntax: {path.name}')
        for name in matches:
            asset = manuscript_asset(manuscript, name)
            if name not in FIGURE_ASSETS:
                raise ValueError(f'Nonallowlisted figure dependency: {name}')
            findings = pdf_anonymity_findings(PdfReader(asset))
            if findings:
                raise ValueError(f'Identity leak in figure {name}: {findings}')
            figures[name] = asset
    return figures


def template_integrity(root=ROOT):
    """Verify exact upstream assets against the separately recorded release."""
    manuscript = root / 'manuscript'
    provenance = json.loads((manuscript/'template/UPSTREAM.json').read_text())
    if provenance.get('release') != LIPICS_RELEASE:
        raise ValueError('Unexpected LIPIcs release provenance')
    actual = {}
    for name in (*TEMPLATE_ASSETS, 'LICENSE.md'):
        relative = 'template/LICENSE.md' if name == 'LICENSE.md' else name
        asset = manuscript_asset(manuscript, relative)
        digest = hashlib.sha256(asset.read_bytes()).hexdigest()
        expected = provenance['files'].get(name)
        if digest != expected:
            raise ValueError(f'Upstream template asset differs from recorded release: {relative}')
        actual[relative] = digest
    return actual


def layout_findings(sources):
    text = '\n'.join(sources.values())
    errors = []
    matches = re.findall(r'\\documentclass(?:\[([^]]*)\])?\{([^}]+)\}', text)
    if len(matches) != 1 or matches[0][1] != 'lipics-v2021':
        errors.append('Exactly one official lipics-v2021 document class is required')
    elif not {'a4paper', 'anonymous'}.issubset(set(matches[0][0].replace(' ', '').split(','))):
        errors.append('Anonymous A4 class options are required')
    if r'\hideLIPIcs' not in text:
        errors.append('Pre-final draft must hide publication metadata with hideLIPIcs')
    if not re.search(r'\\bibliographystyle\{plainurl\}', text):
        errors.append('The official plainurl bibliography style is required')
    disallowed_packages = {'geometry', 'enumitem', 'paralist', 'times', 'newtxtext',
                           'mathptmx', 'fullpage', 'savetrees', 'titlesec', 'setspace'}
    for packages in re.findall(r'\\usepackage(?:\[[^]]*\])?\{([^}]+)\}', text):
        for package in packages.split(','):
            if package.strip() in disallowed_packages:
                errors.append('Template override package: ' + package.strip())
    if re.search(r'\\(?:setlength|addtolength)\s*\{?\\(?:textwidth|textheight|parskip|parindent|baselineskip|oddsidemargin|evensidemargin|topmargin)\b', text):
        errors.append('Custom page or paragraph dimension override')
    if re.search(r'\\(?:renewcommand|renewenvironment)\*?\s*\{?\\?(?:normalsize|small|abstract|maketitle|baselinestretch)\b', text):
        errors.append('Custom font/title/abstract style override')
    return errors


def main_text_page_count(texts):
    start = next((i for i, text in enumerate(texts) if SECTION_TITLES[0] in normalized(text)), None)
    references = next((i for i, text in enumerate(texts)
                       if re.search(r'(?m)^\s*References\s*\d*\s*$', text)), None)
    appendix = next((i for i, text in enumerate(texts)
                     if any(title in normalized(text) for title in APPENDIX_TITLES)), None)
    # Boundary pages are inclusive: the selected manuscript shares the last
    # main-text page with references and the last reference page with Appendix A.
    # These counts intentionally overlap and must not be added as disjoint parts.
    review_end = len(texts) if appendix is None else appendix + 1
    return {'appendix_start_pdf_page': None if appendix is None else appendix + 1,
            'appendix_pages': 0 if appendix is None else len(texts) - appendix,
            'appendix_page_range_inclusive': None if appendix is None else [appendix + 1, len(texts)],
            'review_pages_including_title_and_references': review_end,
            'review_page_range_inclusive': [1, review_end],
            'reference_pages': None if references is None else review_end - references,
            'reference_page_range_inclusive': None if references is None else [references + 1, review_end],
            'main_text_start_pdf_page': None if start is None else start + 1,
            'references_start_pdf_page': None if references is None else references + 1,
            'main_text_pages': None if start is None or references is None else references - start + 1,
            'main_text_page_range_inclusive': None if start is None or references is None else [start + 1, references + 1],
            'page_count_convention': 'Inclusive boundary pages; main text, references and appendices overlap on shared pages.'}


def main_section_positions(text):
    """Locate numbered headings, avoiding prose such as 'The algorithm uses'.

    The optional trailing integer is the LIPIcs review line number extracted
    next to the heading; it is not part of the section title.
    """
    positions = []
    for number, title in enumerate(SECTION_TITLES, 1):
        title_pattern = r'\s+'.join(re.escape(word) for word in title.split())
        match = re.search(rf'(?m)^\s*{number}\s+{title_pattern}\s*\d*\s*$', text)
        positions.append(-1 if match is None else match.start())
    return positions


def abstract_word_count():
    """Count prose words with each formula as one token; an editorial convention."""
    source = uncomment((ROOT / 'manuscript/abstract.tex').read_text())
    for pattern in (r'\$\$.*?\$\$', r'\\\[.*?\\\]', r'\\\(.*?\\\)', r'(?<!\\)\$(?:\\.|[^$])*?(?<!\\)\$'):
        source = re.sub(pattern, ' FORMULA ', source, flags=re.S)
    source = re.sub(r'\\(?:begin|end)\{[^}]+\}', ' ', source)
    source = re.sub(r'\\(?:label|cite\w*)\*?(?:\[[^]]*\])?\{[^}]*\}', ' ', source)
    source = re.sub(r'\\[A-Za-z]+\*?', '', source)
    source = source.replace('{', '').replace('}', '').replace('~', ' ')
    return len(source.split())


def normalized(text):
    return ' '.join(text.split())
