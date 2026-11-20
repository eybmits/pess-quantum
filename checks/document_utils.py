"""Shared mechanical checks for the paper and its two builds (ICALP anonymous, arXiv named)."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TITLE = 'Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum'
SOURCE_KIND = 'One paper in the article class with two builds from the same files: anonymous for ICALP 2027 Track A, named for arXiv.'
ENTRY = 'PESS_Complete_Paper.tex'
# The arXiv build reads the author from AUTHOR_FILE; the ICALP build gets ANONYMOUS_AUTHOR_FILE
# in its place. No other source file may name the author.
AUTHOR_FILE = 'author.tex'
ANONYMOUS_AUTHOR_FILE = 'author-anonymous.tex'
VARIANTS = {'icalp': 'PESS_ICALP', 'arxiv': 'PESS_arXiv'}
# The only text in which the two PDFs may differ: the author line on the title page.
AUTHOR_LINES = {'icalp': 'Anonymous author(s)', 'arxiv': 'Markus Baumann LMU Munich, Germany'}
SUPPLIED_PDF_PATH = 'reference/2026-11-10/PESS_supplied.pdf'
SUPPLIED_PDF_SHA256 = 'c09623681a8e8202cb1bfd2f8c6a9b331cca4cca99c7a5dd89c02a89e48e49b5'
SUPPLIED_PDF_PAGES = 30
PRESERVED_REFERENCE_PDFS = {
    SUPPLIED_PDF_PATH: SUPPLIED_PDF_SHA256,
    'reference/PESS_ICALP_English_Full_Paper.pdf': 'f373afaca07b25bfaaf01c7cd8ed6e2d6c41e83b59b2aa16affd88a322425fc5',
    'reference/PESS_STOC_Expanded.pdf': '743cd471ae2977865766cffe03724dfaf403638dcfbbb585cc454cd15ee3d901',
    'reference/PESS_ICALP_submission.pdf': 'e852d9c9dd4bea071ca6f26b66c182e825398a55c59f1d1faacb08c7ab63d618',
    'reference/PESS_STOC_accessible.pdf': '4ae422a5276a479cd1f26098e5f9fa34f3ce2d5acb6564dd6fe1c8520668c558',
}
# Editorial targets (20 November 2026, tutorial revision). ICALP 2027 Track A sets no page or abstract limit and
# reads the abstract, the references and the ten pages after the title page for sure; these
# numbers only catch accidental growth.
EDITORIAL_MAX_PAGES = 38
EDITORIAL_MAX_ABSTRACT_WORDS = 220
GUARANTEED_PAGES_AFTER_TITLE = 10
SECTION_TITLES = ('Introduction', 'Our techniques', 'Preliminaries', 'Sampling the excess', 'A table and bins', 'Structure: proof of Theorem 1.2', 'The structural property with a constant', 'Representations and windows: proof of Theorems 1.1 and 1.3', 'Random inputs: proof of Theorem 1.4', 'Conclusion and open problems')
APPENDIX_TITLES = ('Proof of Proposition 5.3', 'A lower bound for black-box collision finding', 'Search with a cap, and finite precision', 'Groups and short integer solutions', 'Test programs and formalisation', 'Details on the use of AI tools')
FIGURE_ASSETS = frozenset()
INLINE_FIGURE_SOURCES = frozenset({'techniques.tex'})
CONTENT_ANCHORS = ('Our results', 'Open Question 3', 'Ingredient 1: sampling the excess', 'Ingredient 4: representations', 'Ingredient 5: windows', 'Declaration on the use of AI tools', 'Integer sums', 'Time–space trade-off', 'Modular sums', 'Structural property', 'Random inputs', 'Sum and rank', 'Carry weights and lift', 'Reduction for small', 'Reduction for large', 'Excess sampler', 'Random bins', 'Moments', 'Table with representations', 'Many collisions', 'Polynomial space', 'Local limit theorem', 'Short integer solutions', 'Black-box barrier', 'Relation to the sampler', 'Details on the use of AI tools')
# The proof of the trade-off theorem ends before this heading; its page is recorded.
MAIN_PROOF_END_MARKER = 'Running time in terms of'
# The bibliography style is the plainurl.bst of the LIPIcs author kit, unchanged.
LIPICS_RELEASE = 'v2021.1.3'
TEMPLATE_ASSETS = ('plainurl.bst',)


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
    """Read only the entry point's input tree (which includes AUTHOR_FILE), comments removed."""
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

    visit(manuscript / ENTRY)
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
        if re.search(r'\\begin\{(?:tikzpicture|picture)\}', content) and path.relative_to(manuscript).as_posix() not in INLINE_FIGURE_SOURCES:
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
    """The format of the call: readable type, one column, one-inch margins, A4."""
    text = '\n'.join(sources.values())
    errors = []
    matches = re.findall(r'\\documentclass(?:\[([^]]*)\])?\{([^}]+)\}', text)
    if len(matches) != 1 or matches[0][1] != 'article':
        errors.append('Exactly one article document class is required')
    elif set(matches[0][0].replace(' ', '').split(',')) != {'11pt', 'a4paper'}:
        errors.append('Class options must be 11pt and a4paper (no twocolumn)')
    if not re.search(r'\\usepackage\[margin=1in\]\{geometry\}', text):
        errors.append('One-inch margins are required')
    if not re.search(r'\\bibliographystyle\{plainurl\}', text):
        errors.append('The plainurl bibliography style is required')
    disallowed_packages = {'enumitem', 'paralist', 'times', 'newtxtext', 'mathptmx', 'fullpage',
                           'savetrees', 'titlesec', 'setspace', 'multicol'}
    for packages in re.findall(r'\\usepackage(?:\[[^]]*\])?\{([^}]+)\}', text):
        for package in packages.split(','):
            if package.strip() in disallowed_packages:
                errors.append('Layout override package: ' + package.strip())
    if re.search(r'\\(?:setlength|addtolength)\s*\{?\\(?:textwidth|textheight|parskip|parindent|baselineskip|oddsidemargin|evensidemargin|topmargin)\b', text):
        errors.append('Custom page or paragraph dimension override')
    if re.search(r'\\(?:renewcommand|renewenvironment)\*?\s*\{?\\?(?:normalsize|small|abstract|maketitle|baselinestretch)\b', text):
        errors.append('Custom font/title/abstract style override')
    return errors


def variant_sources(variant, root=ROOT):
    """File name -> bytes of the TeX files of one build; the entry point is called main.tex.

    The ICALP build differs from the arXiv build in AUTHOR_FILE alone.
    """
    manuscript = root / 'manuscript'
    entry = (manuscript / ENTRY).resolve()
    files = {}
    for path in current_sources(root):
        name = 'main.tex' if path == entry else path.relative_to(manuscript.resolve()).as_posix()
        files[name] = path.read_bytes()
    if AUTHOR_FILE not in files:
        raise ValueError(f'The entry point must input {AUTHOR_FILE}')
    if variant == 'icalp':
        files[AUTHOR_FILE] = manuscript_asset(manuscript, ANONYMOUS_AUTHOR_FILE).read_bytes()
    elif variant != 'arxiv':
        raise ValueError(f'Unknown build: {variant}')
    return files


def source_anonymity_findings(root=ROOT):
    """Leaks in any file of the ICALP build, comments included. Empty means that replacing
    AUTHOR_FILE is all it takes to make the paper anonymous."""
    found = {}
    for name, data in variant_sources('icalp', root).items():
        findings = anonymity_findings(data.decode('utf-8'))
        if findings:
            found[name] = findings
    return found


def build_differences(icalp_texts, arxiv_texts):
    """Compare the extracted text of the two PDFs page by page.

    Returns a list of differences that are not the author line; empty means the builds are
    the same paper. Both lists hold one string per page. White space is ignored: the text
    extraction inserts spaces by a heuristic that depends on the internal names of the fonts,
    and these names differ between the two builds because their title pages differ.
    """
    if len(icalp_texts) != len(arxiv_texts):
        return [f'page counts differ: ICALP {len(icalp_texts)}, arXiv {len(arxiv_texts)}']
    found = []
    for number, (anonymous, named) in enumerate(zip(icalp_texts, arxiv_texts), 1):
        anonymous, named = normalized(anonymous), normalized(named)
        if number == 1:
            if named.count(AUTHOR_LINES['arxiv']) != 1 or anonymous.count(AUTHOR_LINES['icalp']) != 1:
                found.append('page 1: author line not found exactly once')
            named = named.replace(AUTHOR_LINES['arxiv'], AUTHOR_LINES['icalp'])
        if ''.join(anonymous.split()) != ''.join(named.split()):
            found.append(f'page {number}: text differs')
    return found


def page_layout(texts):
    """Where the parts of the paper start, in PDF pages (the title page is page 1)."""
    def first(pattern):
        return next((i + 1 for i, text in enumerate(texts) if re.search(pattern, text)), None)

    def heading(number, title):
        words = r'\s+'.join(re.escape(word) for word in title.split())
        return first(rf'(?m)^\s*{number}\s+{words}\s*$')

    sections = {title: heading(number, title) for number, title in enumerate(SECTION_TITLES, 1)}
    appendices = {title: heading('ABCDEFGH'[i], title) for i, title in enumerate(APPENDIX_TITLES)}
    last_read = 1 + GUARANTEED_PAGES_AFTER_TITLE
    return {'pages': len(texts),
            'title_page': 1,
            'section_start_pages': sections,
            'references_start_page': first(r'(?m)^\s*References\s*$'),
            'appendix_start_pages': appendices,
            'pages_read_for_sure': [2, last_read],
            'tradeoff_theorem_proof_ends_on_page': first(re.escape(MAIN_PROOF_END_MARKER)),
            'sections_starting_on_pages_read_for_sure': [t for t, page in sections.items() if page and page <= last_read]}


def main_section_positions(text):
    """Locate numbered section headings in the text of the whole PDF, in order."""
    positions = []
    for number, title in enumerate(SECTION_TITLES, 1):
        title_pattern = r'\s+'.join(re.escape(word) for word in title.split())
        match = re.search(rf'(?m)^\s*{number}\s+{title_pattern}\s*$', text)
        positions.append(-1 if match is None else match.start())
    return positions


def abstract_word_count():
    """Count prose words with each formula as one token; an editorial convention."""
    source = '\n'.join(current_sources().values())
    match = re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}', source, re.S)
    if match is None:
        raise ValueError('No abstract environment in active sources')
    source = match.group(1)
    for pattern in (r'\$\$.*?\$\$', r'\\\[.*?\\\]', r'\\\(.*?\\\)', r'(?<!\\)\$(?:\\.|[^$])*?(?<!\\)\$'):
        source = re.sub(pattern, ' FORMULA ', source, flags=re.S)
    source = re.sub(r'\\(?:begin|end)\{[^}]+\}', ' ', source)
    source = re.sub(r'\\(?:label|cite\w*)\*?(?:\[[^]]*\])?\{[^}]*\}', ' ', source)
    source = re.sub(r'\\[A-Za-z]+\*?', '', source)
    source = source.replace('{', '').replace('}', '').replace('~', ' ')
    return len(source.split())


def normalized(text):
    return ' '.join(text.split())
