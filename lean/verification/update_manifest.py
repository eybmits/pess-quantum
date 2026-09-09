"""Regenerate the source manifest and exhaustive axiom audit.

This script scans declarations and checks for proof-bypass tokens; it does not
prove any theorem. Lean checks the generated Audit.lean.
"""
from pathlib import Path
import hashlib
import json
import re

package = Path(__file__).resolve().parent.parent


def without_comments(source):
    output = []
    i = depth = 0
    while i < len(source):
        if source[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth and source[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif not depth and source[i:i+2] == '--':
            end = source.find('\n', i)
            i = len(source) if end == -1 else end
        else:
            if not depth or source[i] == '\n':
                output.append(source[i])
            i += 1
    if depth:
        raise ValueError('Unclosed block comment')
    return ''.join(output)


manifest = json.loads((package / 'coverage.json').read_text())
modules = []
for path in sorted((package / 'PESS').glob('*.lean')):
    source = without_comments(path.read_text())
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', source):
        raise ValueError(f'Unexpected proof-bypass marker in {path.name}')
    prefix = 'PESS.'
    if path.stem in {'MomentBounds', 'Parameters'}:
        prefix += path.stem + '.'
    names = [prefix + name for name in re.findall(r'^theorem\s+(\w+)', source, re.M)]
    modules.append(dict(module='PESS.' + path.stem,
                        source=str(path.relative_to(package)),
                        sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                        theorem_count=len(names), theorems=names))
manifest['modules'] = modules
manifest['module_count'] = len(modules)
manifest['theorem_count'] = sum(module['theorem_count'] for module in modules)
(package / 'coverage.json').write_text(json.dumps(manifest, indent=2) + '\n')
names = [name for module in modules for name in module['theorems']]
(package / 'PESS.lean').write_text(''.join('import ' + module['module'] + '\n' for module in modules))
(package / 'Audit.lean').write_text(
    'import PESS\n\n' + ''.join('#print axioms ' + name + '\n' for name in names) +
    '\n#check PESS.equal_value_collision_probability\n' +
    '#check PESS.transferEnvelope_bound\n#check PESS.sevenSum_transfer_bound\n')
(package / 'logs/theorem-list.txt').write_text('\n'.join(names) + '\n')
print(f'Prepared audit for {len(names)} theorems in {len(modules)} modules.')
