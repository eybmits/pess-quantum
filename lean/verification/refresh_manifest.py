"""Inventory explicitly named project theorems and regenerate the axiom audit.

This is packaging support, not a proof checker. The generated Audit.lean must
be run by Lean and checked by check_audit.py. Complete algorithm verification
is not inferred from theorem counts or a clean axiom list.
"""
from pathlib import Path
import hashlib
import json
import re

package = Path(__file__).resolve().parent.parent
baseline = json.loads((package / 'baseline_coverage.json').read_text())


def uncomment(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text[i:i+2] == '/-':
            depth += 1
            out.extend('  ')
            i += 2
        elif depth and text[i:i+2] == '-/':
            depth -= 1
            out.extend('  ')
            i += 2
        elif depth:
            out.append('\n' if text[i] == '\n' else ' ')
            i += 1
        elif text[i:i+2] == '--':
            end = text.find('\n', i)
            end = len(text) if end < 0 else end
            out.extend(' ' * (end - i))
            i = end
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError('Unclosed block comment')
    return ''.join(out)


def declarations(source):
    stack, names = [], []
    for line in uncomment(source).splitlines():
        s = line.strip()
        m = re.match(r'namespace\s+(\S+)', s)
        if m:
            stack.append(('namespace', m.group(1)))
            continue
        if re.match(r'(?:noncomputable\s+)?section(?:\s|$)', s):
            stack.append(('section', ''))
            continue
        if re.match(r'end(?:\s|$)', s):
            if stack:
                stack.pop()
            continue
        m = re.search(r'\b(?:theorem|lemma)\s+([\w.?!\'\u2080-\u2089]+)', s)
        if m:
            scope = '.'.join(v for k, v in stack if k == 'namespace')
            names.append(scope + '.' + m.group(1) if scope else m.group(1))
    return names


modules = []
old = {x['module']: x for x in baseline['modules']}
for path in sorted((package / 'PESS').glob('*.lean')):
    module = 'PESS.' + path.stem
    text = path.read_text()
    names = declarations(text)
    if not names:
        raise ValueError(f'No explicit theorem inventory for {path}')
    if module in old and set(names) != set(old[module]['theorems']):
        raise ValueError(f'Baseline theorem inventory mismatch in {module}')
    clean = uncomment(text)
    if re.search(r'\b(?:sorry|admit|axiom|native_decide)\b', clean):
        raise ValueError(f'Forbidden proof shortcut in {module}')
    modules.append({'module': module, 'source': path.relative_to(package).as_posix(),
                    'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                    'theorem_count': len(names), 'theorems': names,
                    'revision': 'baseline' if module in old else 'verification_extension'})

names = [name for module in modules for name in module['theorems']]
assert len(set(names)) == len(names), 'Duplicate theorem names'
coverage = {
    'lean_version': baseline['lean_version'],
    'mathlib_commit': baseline['mathlib_commit'],
    'module_count': len(modules), 'theorem_count': len(names),
    'baseline_theorem_count': baseline['theorem_count'],
    'full_quantum_algorithm_formalized': False,
    'closed_main_algorithm_theorem': None,
    'formalization_status': 'PARTIAL_COMPONENT_VERIFICATION',
    'modules': modules,
    'exclusions': [
        'uniform costed executable construction of the entire PESS quantum algorithm',
        'Johnson spectral gap and MNRS capped quantum search',
        'BLPS sparse-memory compression construction and complexity',
        'all-prefix sparsity of the full circuit including workspace and address bits',
        'uniform finite-gate synthesis and accumulated implementation error',
        'prime density, capped sampling and actual modular-bin probability composition',
        'integrated reversible QRAQM DP/dictionary/rank-select circuits and costs',
        'Jin-Williams-Zhang structural reduction and small-excess algorithm',
        'end-to-end success probability and worst-case time/space bounds',
        '7-SUM refinement, novelty and publication acceptance'
    ],
    'scope_warning': 'Explicit statement types and model interfaces matter in addition to the axiom audit. No paper-level algorithm theorem is certified.'
}
(package / 'coverage.json').write_text(json.dumps(coverage, indent=2) + '\n')
(package / 'PESS.lean').write_text(''.join('import ' + m['module'] + '\n' for m in modules))
(package / 'Audit.lean').write_text('import PESS\n\n' + ''.join('#print axioms ' + name + '\n' for name in names))
print(json.dumps({'modules': len(modules), 'named_theorems': len(names),
                  'new_named_theorems': len(names)-baseline['theorem_count'],
                  'end_to_end_certified': False}, indent=2))
