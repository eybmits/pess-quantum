"""Shared mechanical checks for the current reconstructed article."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TITLE = 'A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum'
SUPPLIED_PDF_SHA256 = '4ae422a5276a479cd1f26098e5f9fa34f3ce2d5acb6564dd6fe1c8520668c558'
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


def current_sources():
    """Read only the entry point's input tree, excluding historical documents."""
    manuscript = ROOT / 'manuscript'
    sources = {}

    def visit(path):
        path = path.resolve()
        if path in sources:
            return
        if not path.is_relative_to(manuscript.resolve()):
            raise ValueError(f'Manuscript input escapes its source directory: {path}')
        sources[path] = uncomment(path.read_text())
        for stem in re.findall(r'\\input\{([^}]+)\}', sources[path]):
            visit(manuscript / (stem if stem.endswith('.tex') else stem + '.tex'))

    visit(manuscript / 'PESS_Complete_Paper.tex')
    return sources


def abstract_word_count():
    """Count prose words, with each inline/display formula as a single token.

    This is an explicitly documented editorial convention, not a venue rule.
    It avoids counting TeX environment names, commands or displayed math syntax
    as prose and works for both dollar and bracket math delimiters.
    """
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
