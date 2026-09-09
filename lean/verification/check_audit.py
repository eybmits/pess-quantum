"""Check the completeness and allowed-axiom list of a Lean #print axioms log.

This script does not prove theorems; Lean produces the log being inspected.
"""
from pathlib import Path
import json
import re
import sys

package = Path(__file__).resolve().parent.parent
manifest = json.loads((package / 'coverage.json').read_text())
expected = {name for module in manifest['modules'] for name in module['theorems']}
log = Path(sys.argv[1] if len(sys.argv) > 1 else 'audit-output.txt').read_text()
found = {}
for name, dependencies in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", log):
    found[name] = {x.strip() for x in dependencies.split(',') if x.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
    found[name] = set()
missing = expected - found.keys()
extra = found.keys() - expected
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
forbidden = {name: sorted(deps - allowed) for name, deps in found.items() if deps - allowed}
if missing or extra or forbidden:
    print(json.dumps({'missing': sorted(missing), 'extra': sorted(extra), 'forbidden': forbidden}, indent=2))
    raise SystemExit(1)
print(f'PASS: all {len(expected)} theorems audited; only permitted standard axioms observed.')
