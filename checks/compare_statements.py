"""Statements and proofs of the paper against the archived tutorial version of 20 November 2026.

The short version was produced from that version by scripts. This check repeats their comparison:
every theorem-like statement and every proof of the archived version must occur in the current
manuscript, identical after the declared replacements of checks/statement_replacements.json, each
of which must match its source file exactly once. Blocks that the archived version does not have
must be listed there as additions, and blocks that the paper no longer has as removals. It compares texts; it does not check any mathematics.
"""
import json
import re
import sys
from document_utils import ROOT

OLD = ROOT / 'history/2026-11-20-tutorial-version/manuscript'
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


def main():
    old, applied = {}, 0
    for stem in RECORD['archived_files']:
        text = (OLD / (stem + '.tex')).read_text()
        for before, after in RECORD['replacements'].get(stem, []):
            assert text.count(before) == 1, f'{stem}: replacement source must occur exactly once: {before[:60]}'
            applied += 1
        found = blocks(text)
        for before, after in RECORD['replacements'].get(stem, []):
            before, after = ' '.join(before.split()), ' '.join(after.split())
            assert any(before in value for value in found.values()), f'{stem}: replacement touches no statement or proof: {before[:60]}'
            found = {key: ' '.join(value.replace(before, after).split()) for key, value in found.items()}
        assert not set(found) & set(old), 'A label occurs in two archived files'
        old.update(found)
    new = {}
    for path in sorted(NEW.glob('*.tex')):
        found = blocks(path.read_text())
        assert not set(found) & set(new), f'A label occurs twice in the manuscript: {sorted(set(found) & set(new))}'
        new.update(found)
    changed = sorted(key for key in old if key in new and old[key] != new[key])
    missing = sorted(set(old) - set(new))
    added = sorted(set(new) - set(old))
    report = {'archived_blocks': len(old), 'identical_after_declared_replacements': len(old) - len(changed) - len(missing),
              'changed': changed, 'missing': missing, 'added': added, 'declared_replacements': applied,
              'scope': 'Text comparison by label with history/2026-11-20-tutorial-version; not a check of the mathematics.'}
    print(json.dumps(report, indent=2))
    if changed or missing != sorted(RECORD.get('removed', [])) or added != sorted(RECORD['added']):
        sys.exit('Statements or proofs differ from the archived version beyond the declared replacements')


if __name__ == '__main__':
    main()
