"""Statements and proofs that the merged paper of 23 November 2026 keeps from its two sources.

The paper takes Version 1 (history/2026-11-23-11-50-version) as its base and adds the trade-off and
the random-input theorem from Version 2 (history/2026-11-23-19-page-version). For each source,
checks/statement_replacements.json lists the blocks that are kept: each must be identical to the
block of the source after the declared replacements, each of which must occur exactly once. A block
may have a new label; "labels" maps it to its label in the source. Blocks that were rewritten are
not compared. This compares texts; it does not check any mathematics.
"""
import json
import re
import sys
from document_utils import ROOT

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
            ref = re.search(r'Proof of \\cref\{([^}]+)\}(\([a-z]\))?', m.group(4) or '')
            key = 'proof:' + (ref.group(1) + (ref.group(2) or '') if ref else str(last))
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


def old_key(key, labels):
    """The key of a block in its source, following the label map (also for 'proof:' keys)."""
    if key.startswith('proof:'):
        body = key[len('proof:'):]
        suffix = re.search(r'\([a-z]\)$', body)
        base = body[:suffix.start()] if suffix else body
        return 'proof:' + labels.get(base, base) + (suffix.group(0) if suffix else '')
    return labels.get(key, key)


def main():
    new, report, failed = collect(NEW), {}, False
    for source, spec in RECORD['sources'].items():
        old = collect(ROOT / source)
        changed, applied = [], 0
        for key in spec['identical']:
            text = old[old_key(key, spec.get('labels', {}))]
            for before, after in spec.get('replacements', {}).get(key, []):
                assert text.count(before) == 1, f'{key}: replacement source must occur exactly once: {before[:60]}'
                text = text.replace(before, after)
                applied += 1
            if text != new.get(key):
                changed.append(key)
        failed |= bool(changed)
        report[source] = {'compared_blocks': len(spec['identical']),
                          'identical_after_declared_replacements': len(spec['identical']) - len(changed),
                          'changed': changed, 'declared_replacements': applied}
    print(json.dumps({'sources': report,
                      'not_compared': 'statements and proofs that were rewritten in the merge',
                      'scope': 'Text comparison by label with the two archived versions; not a check of the mathematics.'},
                     indent=2))
    if failed:
        sys.exit('A kept statement or proof differs from its source beyond the declared replacements')


if __name__ == '__main__':
    main()
