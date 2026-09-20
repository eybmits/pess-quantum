"""Regenerate the inventory from checked sources and explicit versioned roles.

manuscript_roles.json distinguishes current reused components from historical
labels. Changing that mapping never establishes a new Lean theorem.
"""
from pathlib import Path
import json
import re

package = Path(__file__).resolve().parent.parent
coverage = json.loads((package / 'coverage.json').read_text())
spec = json.loads((package / 'verification/manuscript_roles.json').read_text())
roles = {item['module']: item for item in spec['modules']}
assert set(roles) == {item['module'] for item in coverage['modules']}
statements, modules = [], []
for module in coverage['modules']:
    item = dict(roles[module['module']])
    assert item['source'] == module['source']
    assert item['theorem_count'] == module['theorem_count']
    modules.append(item)
    source = (package / module['source']).read_text()
    for theorem in module['theorems']:
        name = theorem.split('.')[-1]
        match = re.search(r'\b(?:theorem|lemma)\s+' + re.escape(name) + r'(?=\s|\()', source)
        if match is None:
            raise ValueError(f'Declaration not located: {theorem}')
        statement = {k: v for k, v in item.items() if k != 'theorem_count'}
        statement.update(theorem=theorem, source_sha256=module['sha256'],
                         declaration_line=source[:match.start()].count('\n') + 1)
        if name in {'controlled_inverse_cleanup', 'controlled_member_cleanup'}:
            statement['explicit_conditional_interface'] = 'Supplied LinearEquiv sampler and its preparation equation; no sampler construction.'
        statements.append(statement)
result = dict(spec['metadata'], modules=modules, statements=statements)
(package / 'manuscript_map.json').write_text(json.dumps(result, indent=2) + '\n')

def labels(values):
    return ', '.join('`' + value + '`' for value in values) or '—'

lines = [spec['markdown_intro'].rstrip(), '',
         '| Module | Count | Current role | Current related labels | Historical labels | Checked component and boundary |',
         '| --- | ---: | --- | --- | --- | --- |']
for item in modules:
    role = ('Reused finite component' if item['current_manuscript_role'] == 'reused_component'
            else 'Historical / alternative')
    fields = ['`' + item['module'].removeprefix('PESS.') + '`', str(item['theorem_count']), role,
              labels(item['related_manuscript_labels']), labels(item['historical_manuscript_labels']),
              ' '.join(item[key] for key in ['supported_component', 'formalization_boundary', 'current_manuscript_scope'])]
    lines.append('| ' + ' | '.join(fields) + ' |')
(package / 'MANUSCRIPT_MAP.md').write_text('\n'.join(lines) + '\n' + spec['markdown_footer'])
print(f'Mapped {len(statements)} retained statements in {len(modules)} modules; no new proof check.')
