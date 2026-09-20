"""Check source/evidence consistency without claiming an additional proof.

Lean checks the proofs; this script ensures the delivered source bytes match
the recorded checks and the statement-to-manuscript map is complete.
"""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

package = Path(__file__).resolve().parent.parent
coverage = json.loads((package / 'coverage.json').read_text())
record = json.loads((package / 'logs/recheck.json').read_text())
mapping = json.loads((package / 'manuscript_map.json').read_text())
certificate = json.loads((package / 'verification_certificate.json').read_text())
expected = {n for m in coverage['modules'] for n in m['theorems']}
assert len(expected) == coverage['theorem_count'] == certificate['named_theorems_checked']
assert len(coverage['modules']) == certificate['modules_checked']
assert {x['theorem'] for x in mapping['statements']} == expected
assert len(mapping['statements']) == len(expected)
assert certificate == json.loads((package.parent / 'verification_certificate.json').read_text())
assert mapping['schema_version'] == 2
for key in ['current_claw_restriction_formalized', 'current_sparse_residue_search_formalized',
            'current_exponent_formulas_formalized']:
    assert mapping[key] is certificate[key] is False
labels = set()
for path in (package.parent / 'manuscript').glob('*.tex'):
    labels.update(re.findall(r'\\label\{([^}]+)\}', path.read_text()))
mapped_modules = {item['module']: item for item in mapping['modules']}
for item in mapping['modules'] + mapping['statements']:
    assert set(item['related_manuscript_labels']) <= labels, item
    assert item['historical_manuscript_commit'] == certificate['historical_manuscript_commit']
    if item['current_manuscript_role'] == 'historical_alternative_component':
        assert item['related_manuscript_labels'] == [], item
    else:
        assert item['current_manuscript_role'] == 'reused_component', item
for item in mapping['statements']:
    module = mapped_modules[item['module']]
    for key in ['related_manuscript_labels', 'historical_manuscript_labels',
                'current_manuscript_role', 'current_manuscript_scope']:
        assert item[key] == module[key], (item['theorem'], key)
checks = {x['module']: x for x in record['checks']}
assert record['all_passed'] is True
for check in record['checks']:
    actual = hashlib.sha256((package / check['source']).read_bytes()).hexdigest()
    assert actual == check['source_sha256'], f"Stale kernel check: {check['source']}"
    assert check['exit_code'] == check['expected_exit_code'], check
    assert (package / check['log']).is_file(), check['log']
for module in coverage['modules']:
    actual = hashlib.sha256((package / module['source']).read_bytes()).hexdigest()
    assert actual == module['sha256'] == checks[module['module']]['source_sha256'], module['source']
assert checks['Smoke']['exit_code'] == 0
assert checks['Reject']['exit_code'] == 1
assert "tactic 'rfl' failed" in (package / checks['Reject']['log']).read_text()
assert certificate['closed_main_algorithm_theorem'] is None
assert certificate['whole_quantum_algorithm_formalized'] is False
subprocess.run([sys.executable, str(package / 'verification/check_audit.py'),
                str(package / 'logs/Audit.log')], check=True)
report = {'status': 'PASS', 'modules': len(coverage['modules']), 'named_theorems': len(expected),
          'all_recorded_source_hashes_match': True, 'complete_manuscript_map': True,
          'current_label_destinations_valid': True,
          'current_and_historical_roles_separated': True,
          'current_exponent_formulas_formalized': False,
          'end_to_end_algorithm_certified': False,
          'scope': 'Release consistency check of the recorded Lean evidence; not a new proof checker.'}
(package / 'logs/release_check.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
