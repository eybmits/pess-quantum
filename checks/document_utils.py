"""Shared mechanical checks for the anonymous ICALP preparation draft."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TITLE = 'A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum'
SUPPLIED_PDF_SHA256 = '4ae422a5276a479cd1f26098e5f9fa34f3ce2d5acb6564dd6fe1c8520668c558'
EDITORIAL_MAX_PAGES = 18
EDITORIAL_MAX_REVIEW_PAGES = 12
EDITORIAL_MAX_MAIN_PAGES = 10
APPENDIX_TITLES = ('Implementation details for the search',
                   'Derivation of the variable-time hybrid',
                   'Details of the structural reduction',
                   'Short-seed sampling of collision pairs')
LIPICS_RELEASE = 'v2021.1.3'
TEMPLATE_ASSETS = ('lipics-v2021.cls', 'plainurl.bst', 'cc-by.pdf',
                   'lipics-logo-bw.pdf', 'orcid.pdf')
SECTION_TITLES = (
    'The problem and the result',
    'Measuring how many collisions are available',
    'Making smaller search domains accessible',
    'Quantum search inside a bin',
    'The uniform excess algorithm',
    'From collision excess to PESS',
    'Related work and scope',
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
                     if APPENDIX_TITLES[0] in normalized(text)), None)
    return {'appendix_start_pdf_page': None if appendix is None else appendix + 1,
            'appendix_pages': None if appendix is None else len(texts) - appendix,
            'review_pages_including_title_and_references': appendix,
            'reference_pages': None if appendix is None or references is None else appendix - references,
            'main_text_start_pdf_page': None if start is None else start + 1,
            'references_start_pdf_page': None if references is None else references + 1,
            'main_text_pages': None if start is None or references is None else references - start}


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
