"""Statements and proofs that the short paper keeps, against the 36-page version of 22 November 2026.

The worst-case proofs were rewritten for the short paper and are not compared. The four main
theorems and the whole proof for random inputs were kept: each block listed in
checks/statement_replacements.json must be identical after the declared replacements, each of
which must occur exactly once. It compares texts; it does not check any mathematics.
"""
import json
import re
import sys
from document_utils import ROOT

OLD = ROOT / 'history/2026-11-22-36-page-version/manuscript'
NEW = ROOT / 'manuscript'
ENVS = r'(theorem|lemma|proposition|corollary|remark|conjecture)'
RECORD = json.loads((ROOT / 'checks/statement_replacements.json').read_text())


def blocks(text):
    """label -> environment text, and 'proof:label' -> proof text, in the order of the file."""
    found, last = {}, None
    pattern = (r'\\begin\{' + ENVS + r'\}(\[[^\]]*\])?(.*?)\\end\{\1\}'
               r'|\\begin\{proof\}(\[[^\]]*\])?(.*?)\\end\{proof\}')
    for m in re.finditer(pattern, text, re.S):
        if m.group(1):
            last = re.search(r'\\label\{([^}]+)\}', m.group(3)).group(1)
            key = last
        else:
            ref = re.search(r'Proof of \\cref\{([^}]+)\}', m.group(4) or '')
            key = 'proof:' + (ref.group(1) if ref else str(last))
        assert key not in found, f'Two blocks for {key}'
        found[key] = ' '.join(re.sub(r'(?m)(?<!\\)%.*$', '', m.group(0)).split())
    return found


def collect(folder):
    found = {}
    for path in sorted(folder.glob('*.tex')):
        part = blocks(path.read_text())
        assert not set(part) & set(found), f'A label occurs twice: {path.name}'
        found.update(part)
    return found


def main():
    old, new, changed, applied = collect(OLD), collect(NEW), [], 0
    for key in RECORD['identical']:
        text = old[key]
        for before, after in RECORD['replacements'].get(key, []):
            assert text.count(before) == 1, f'{key}: replacement source must occur exactly once: {before[:60]}'
            text = text.replace(before, after)
            applied += 1
        if text != new.get(key):
            changed.append(key)
    print(json.dumps({'compared_blocks': len(RECORD['identical']),
                      'identical_after_declared_replacements': len(RECORD['identical']) - len(changed),
                      'changed': changed, 'declared_replacements': applied,
                      'not_compared': 'the rewritten worst-case statements and proofs',
                      'scope': 'Text comparison by label with history/2026-11-22-36-page-version; not a check of the mathematics.'}, indent=2))
    if changed:
        sys.exit('A kept statement or proof differs from the 36-page version beyond the declared replacements')


if __name__ == '__main__':
    main()
