"""Shared mechanical checks for the paper and its two builds (ICALP anonymous, arXiv named)."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TITLE = 'Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum'
SOURCE_KIND = 'One paper with two builds from the same files: anonymous in the LIPIcs class for ICALP 2027 Track A, named in the article class for arXiv.'
ENTRY = 'PESS_Complete_Paper.tex'
# AUTHOR_FILE is the frame (class and front matter); the ICALP build gets ANONYMOUS_AUTHOR_FILE
# in its place. No other source file may name the author.
AUTHOR_FILE = 'frame.tex'
ANONYMOUS_AUTHOR_FILE = 'frame-icalp.tex'
VARIANTS = {'icalp': 'PESS_ICALP', 'arxiv': 'PESS_arXiv'}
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
# The author's brief of 24 November 2026 for the complete rewrite set a strict maximum of 20 pages
# for everything: title page, main text, references, appendices and declarations. On 30 November 2026
# the author allowed 21 pages for the restructuring that puts the main result first, and later on
# the same day 23 pages for the rewrite in two levels (informal lemmas in the text, exact ones in
# the appendices). On 6 December 2026 the author allowed one or two more pages for the revision of
# Appendices A to F, with the main text unchanged (Acknowledgments still on page 11 of the ICALP build).
# The outline that the author approved on 9 December 2026 (see SECTION_TITLES) aims at 22 to 23 pages; the
# arXiv build has 23 and the ICALP build 24 (the proof of Theorem 2.2 moved to Appendix A, so Table 3
# floats to page 24); the Acknowledgments still end on page 11 of the ICALP build. On 10 December 2026, after a
# review, Section 3 got Table 2 with the terms so far (the notation table is now Table 3, the table of
# machine checks Table 4), the proof of Corollary 2.3 and the short runs (Corollary A.4) moved to Appendix A,
# and the caption of Table 4 states the limits of the Lean checks. The proof of Lemma 5.3 was then written
# out with explicit constants (chi = 2^12 P^2), and Table 4 moved to the start of Appendix E; the builds have
# 24 (arXiv) and 25 (ICALP) pages.
EDITORIAL_MAX_PAGES = 23
# On 30 November 2026 the author asked for an abstract of at most 180 words that gives the big picture
# and can be read without background knowledge (250 words before, for four results stated with their bounds).
# On 5 December 2026 the author allowed up to 200 words, and on 6 December 2026 asked again for at most 180
# words: the problem, then excess sampling, then the results with few numbers. On 9 December 2026 the author
# asked for more context for readers outside the field; the abstract then has 200 words.
EDITORIAL_MAX_ABSTRACT_WORDS = 200
GUARANTEED_PAGES_AFTER_TITLE = 10
# Since the rewrite of 24 November 2026: one technique (excess sampling) and its consequences without
# QRACM (the main result), with short quantum runs, with QRACM and in polynomial space; proofs in
# Appendices A-G. Since 30 November 2026 the sections follow this order, the main result first.
# Since the round of the same day for the reading flow (no run-in headings, seven numbered statements
# in the text) the open questions are a section of their own. A further round of the same day, after an
# outside critique of the presentation, merged the auxiliary statements: Section 3 has no subsections and
# proves its reductions, and there are three appendices (tools; proofs for Section 3; proofs for
# Sections 4 to 6) with five numbered statements in place of seven appendices with eleven.
# On 3 December 2026 the author asked for a rewrite that leads with the technique: Section 2 states the
# sampler for every finite abelian group (Cancellation Lemma, Theorem 2.2, Corollary 2.3), and Sections 3
# to 6 are named after the way in which inputs are recovered from a sampled value.
# On 4 December 2026, after an outside review, Section 3 states the table lemma and the draw proposition
# (Lemma 3.1 and Proposition 3.2, before Lemma A.2 and Proposition A.3) and writes its cost balance as
# equations, and Sections 4 and 6 are cut to one paragraph and their theorem each.
# On 9 December 2026 the author approved a new outline, a new title and a framing: a quantum computer learns
# the sum that two subsets share before it has found either subset. The introduction states the three main
# results (Theorems 1.1 to 1.3). Sections 2 to 5 each add one ingredient (the excess, compressed tables, the
# distance from 1, 2, 4, ..., tables read in superposition), state its lemmas and prove one theorem.
# Appendix A holds the notation, the model and the tools that several proofs use, Appendices B to D prove the
# lemmas of Sections 3 to 5, and Appendix E lists what is checked by machine. Cut from the paper: short
# quantum runs of the whole algorithm (the sampler keeps them, Corollary A.4), polynomial space, the classical
# recovery in time O*(F), and the figure of the algorithm for PESS.
SECTION_TITLES = ('Introduction', 'The excess sampler', 'Sums modulo q: proof of Theorem 1.1',
                  'PESS: proof of Theorem 1.2', 'QRACM: proof of Theorem 1.3', 'Conclusion and open questions')
SECTION_LABELS = ('sec:intro', 'sec:excess', 'sec:modular', 'sec:pess', 'sec:qracm', 'sec:open')
APPENDIX_TITLES = ('Notation, model and tools', 'Proofs for Section 3: tables, draws and recovery',
                   'Proofs for Section 4: near and far instances',
                   'Proofs for Section 5: sampling, recovery and draws with QRACM', 'What is machine-checked')
APPENDIX_LABELS = ('app:tools', 'app:modular', 'app:pess', 'app:qracm', 'app:checked')
FIGURE_ASSETS = frozenset()
# Figure 1 (the example 1, 2, 3 and its excess) is drawn in intro.tex. It is the only figure.
INLINE_FIGURE_SOURCES = frozenset({'intro.tex'})
# In the order of the paper: the numbers of the statements, the names that the lemmas carry in brackets,
# and the headings of the proofs that stand apart from their statements.
CONTENT_ANCHORS = ('Theorem 1.1', 'Theorem 1.2', 'Theorem 1.3',
                   'Lemma 2.1', 'Cancellation', 'Theorem 2.2', 'Excess sampler', 'Corollary 2.3',
                   'Lemma 3.1', 'Tables', 'Lemma 3.2', 'Draw', 'Lemma 3.3', 'Recover', 'Proof of Theorem 1.1',
                   'Lemma 4.1', 'Near', 'Lemma 4.2', 'Far', 'Proof of Theorem 1.2', 'Corollary 4.3',
                   'Lemma 5.1', 'Sample with a prepared factor', 'Lemma 5.2', 'Recover with QRACM',
                   'Lemma 5.3', 'Draw with QRACM', 'Proof of Theorem 1.3',
                   'Conclusion and open questions', 'Formalisation', 'Acknowledgments',
                   'Lemma A.1', 'Capped amplification', 'Proof of Corollary 2.3', 'Lemma A.2', 'Guesses',
                   'Lemma A.3', 'A random residue class', 'Corollary A.4', 'Short runs',
                   'Proof of Lemma 3.1', 'Proof of Lemma 3.2', 'Proof of Lemma 3.3',
                   'Proof of Lemma 4.1', 'Proof of Lemma 4.2',
                   'Proof of Lemma 5.1', 'Proof of Lemma 5.2', 'Proof of Lemma 5.3')
# The bibliography style is the plainurl.bst of the LIPIcs author kit, unchanged.
LIPICS_RELEASE = 'v2021.1.3'
CLASS_ASSETS = ('lipics-v2021.cls', 'cc-by.pdf', 'orcid.pdf', 'lipics-logo-bw.pdf')
TEMPLATE_ASSETS = ('plainurl.bst', *CLASS_ASSETS)
VARIANT_ASSETS = {'icalp': TEMPLATE_ASSETS, 'arxiv': ('plainurl.bst',)}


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
        'author_name': r'\b(?:Markus|Baumann|Jonas|Stein|Poppel|W\S{0,4}lckert|Hager|Linnhoff|Popien)\b',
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


def layout_findings(sources, variant='icalp'):
    """ICALP: the unmodified LIPIcs class. arXiv: article, 11pt, one-inch margins. Both: A4, plainurl."""
    text = '\n'.join(sources.values())
    errors = []
    wanted = {'icalp': ('lipics-v2021', {'a4paper', 'UKenglish', 'cleveref', 'autoref', 'anonymous', 'numberwithinsect'}),
              'arxiv': ('article', {'11pt', 'a4paper'})}[variant]
    matches = re.findall(r'\\documentclass(?:\[([^]]*)\])?\{([^}]+)\}', text)
    if len(matches) != 1 or (matches[0][1], set(matches[0][0].replace(' ', '').split(','))) != wanted:
        errors.append(f'The {variant} build requires the class and options {wanted}')
    if variant == 'arxiv' and not re.search(r'\\usepackage\[margin=1in\]\{geometry\}', text):
        errors.append('One-inch margins are required')
    if variant == 'icalp' and re.search(r'\\usepackage(?:\[[^]]*\])?\{geometry\}|\\geometry\{|\\(?:setlength|addtolength)\b', text):
        errors.append('The LIPIcs layout must not be changed')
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


def numbering(aux):
    """Label -> printed number, and citation key -> number, from a main.aux file."""
    found = {key: number for key, number in re.findall(r'\\newlabel\{([^}@]+)\}\{\{([^}]*)\}', aux)
             if key not in ('LastPage', 'TotPages', 'NAT@parse') and not key.startswith(('lipics', 'linenumber', 'line:', 'tocindent'))}
    found.update({'cite:' + key: number for key, number in re.findall(r'\\bibcite\{([^}]+)\}\{([^}]+)\}', aux)})
    return found


def build_differences(icalp_aux, arxiv_aux):
    """The builds share every source except the frame, which packaging and tests enforce. Their
    classes break pages differently, so what is compared here is that every label and every
    citation has the same number in both. Empty means no difference."""
    icalp, arxiv = numbering(icalp_aux), numbering(arxiv_aux)
    if not icalp or not arxiv:
        return ['no numbering found']
    return [f'{key}: ICALP {icalp.get(key)}, arXiv {arxiv.get(key)}'
            for key in sorted(set(icalp) | set(arxiv)) if icalp.get(key) != arxiv.get(key)]


def built_aux(variant, root=ROOT):
    return (root / 'build' / variant / 'main.aux').read_text(errors='replace')


def page_layout(texts, aux):
    """Where the parts of the paper start, in PDF pages (the title page is page 1)."""
    pages = {key: int(page) for key, page in re.findall(r'\\newlabel\{([^}@]+)\}\{\{[^}]*\}\{(\d+)\}', aux)}
    sections = {title: pages.get(label) for title, label in zip(SECTION_TITLES, SECTION_LABELS)}
    references = next((i + 1 for i in range(len(texts) - 1, -1, -1) if re.search(r'(?m)^\s*(?:\d+\s*)?References\s*\d*\s*$', texts[i])), None)
    last_read = 1 + GUARANTEED_PAGES_AFTER_TITLE
    return {'pages': len(texts), 'title_page': 1, 'section_start_pages': sections,
            'references_start_page': references,
            'main_text_pages_without_title_page_and_bibliography': references - 2 if references else None,
            'appendix_start_pages': {title: pages.get(label) for title, label in zip(APPENDIX_TITLES, APPENDIX_LABELS)},
            'pages_read_for_sure': [2, last_read],
            'sections_starting_on_pages_read_for_sure': [t for t, page in sections.items() if page and page <= last_read]}


def main_section_positions(text):
    """Locate the section titles in the text of the whole PDF, each after the one before it."""
    text, positions, start = normalized(text), [], 0
    for title in SECTION_TITLES:
        start = text.find(title, start)
        positions.append(start)
        if start < 0:
            break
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
