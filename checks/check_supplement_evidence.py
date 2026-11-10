"""Check preserved supplement bytes and replay records; do not rerun Lean."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

manifest = json.loads((ROOT/'supplement/supplied_manifest.json').read_text())
actual = {p.relative_to(ROOT/'supplement/supplied').as_posix()
          for p in (ROOT/'supplement/supplied').rglob('*') if p.is_file()}
assert actual == set(manifest['files'])
for name, expected in manifest['files'].items():
    assert sha(ROOT/'supplement/supplied'/name) == expected, name
report = json.loads((ROOT/'checks/supplement_validation.json').read_text())
assert report['status'] == 'PASS'
assert sha(ROOT/report['wrapper']) == report['wrapper_sha256']
for record in report['checks']:
    assert record['exit_code'] == 0 and record['status'] == 'PASS'
    assert sha(ROOT/record['log']) == record['log_sha256'], record['name']
lean = report['lean']
assert sha(ROOT/lean['source']) == lean['source_sha256']
assert sha(ROOT/lean['audit_log']) == lean['audit_sha256']
assert lean['current_paper_end_to_end_verified'] is False
assert report['full_numerical_schedule_rerun'] is False
print(json.dumps({'status':'PASS', 'supplied_files':len(actual),
                  'replay_logs':len(report['checks']),
                  'scope':'Integrity of the recorded bounded replay and component Lean check; no fresh compilation by this command.'},indent=2))
