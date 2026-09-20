"""Build and audit the current additions, without asserting algorithm closure.

Run from any directory with the pinned Lake/Lean toolchain on PATH.
coverage_current.json is a reviewed source/declaration inventory, not a proof.
Lean checks the source and produces the transitive axiom report.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys
from datetime import datetime, timezone

package = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--log-dir', type=Path, default=package/'logs/current')
args = parser.parse_args()
logs = args.log_dir.resolve()
logs.mkdir(parents=True, exist_ok=True)
coverage = json.loads((package/'coverage_current.json').read_text())
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
commands = []


def run(label, argv, expected=0):
    result = subprocess.run(argv, cwd=package, text=True, capture_output=True)
    (logs/(label+'.log')).write_text(result.stdout+result.stderr)
    commands.append({'label': label, 'argv': argv, 'exit_code': result.returncode,
                     'expected_exit_code': expected, 'log': label+'.log'})
    if result.returncode != expected:
        print(result.stdout+result.stderr)
        raise RuntimeError(f'{label}: unexpected exit code {result.returncode}')
    return result.stdout+result.stderr


version = run('toolchain', ['lake','env','lean','--version'])
assert 'version 4.19.0,' in version, version
manifest = json.loads((package/'lake-manifest.json').read_text())
mathlib = next(p for p in manifest['packages'] if p['name']=='mathlib')
assert mathlib['rev'] == coverage['mathlib_commit']
expected = set()
source_hashes = {}
for module in coverage['modules']:
    path = package/module['source']
    text = path.read_text()
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    assert actual == module['sha256'], f'source inventory stale: {path}'
    # This source convention deliberately uses one namespace per module and
    # public theorem declarations. Inventory every theorem, not a hand-picked subset.
    declarations = re.findall(r'^theorem\s+([A-Za-z_][A-Za-z0-9_\']*)', text, re.M)
    names = {module['namespace']+'.'+name for name in declarations}
    assert names == set(module['theorems']), f'declaration inventory stale: {path}'
    assert not expected.intersection(names), 'duplicate declarations'
    expected.update(names)
    source_hashes[module['source']] = actual
assert len(expected) == coverage['new_theorem_count']
audit_source = 'import PESS.Current\n\n'+''.join(
    '#print axioms '+name+'\n' for name in sorted(expected))
assert (package/'CurrentAudit.lean').read_text() == audit_source
build = run('build', ['lake','build','PESS.Current'])
assert 'error:' not in build.lower(), build
axioms = run('axioms', ['lake','env','lean','CurrentAudit.lean'])
found = {}
for name,deps in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", axioms):
    assert name not in found
    found[name] = {d.strip() for d in deps.split(',') if d.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", axioms):
    assert name not in found
    found[name] = set()
assert set(found) == expected, {'missing': sorted(expected-set(found)),
                                'extra': sorted(set(found)-expected)}
forbidden = {n: sorted(ds-allowed) for n,ds in found.items() if ds-allowed}
assert not forbidden, forbidden
smoke = run('smoke', ['lake','env','lean','provenance/controls/Smoke.lean'])
reject = run('reject', ['lake','env','lean','provenance/controls/Reject.lean'],1)
assert "'smoke' does not depend on any axioms" in smoke
assert "tactic 'rfl' failed" in reject and '0 = 1' in reject
report = {
    'checked_at_utc': datetime.now(timezone.utc).isoformat(),
    'status': 'PASS', 'lean_version': version.strip(),
    'mathlib_commit': mathlib['rev'],
    'modules': len(coverage['modules']), 'new_named_theorems': len(expected),
    'all_inventory_declarations_audited': True,
    'allowed_axioms': sorted(allowed), 'forbidden_axioms': forbidden,
    'source_sha256': source_hashes, 'commands': commands,
    'positive_control': 'PASS', 'false_statement_control': 'REJECTED_AS_EXPECTED',
    'end_to_end_algorithm_verified': False,
    'closed_main_algorithm_theorem': None,
    'scope': 'Fresh Lean compilation and transitive axiom audit of finite/algebraic components, executable candidate selection, and recursive PMF rejection sampling with draw counting. No costed quantum program or headline algorithm theorem is provided.',
    'dependency_check_scope': 'Pinned downloaded mathlib binary cache; no full fresh mathlib rebuild or independent proof checker run.'}
(logs/'verification.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['commands','source_sha256']},indent=2))
