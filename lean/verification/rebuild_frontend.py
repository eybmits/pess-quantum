"""Rebuild the package using the provided official-frontend embedding driver.

Normal users should prefer the Lake commands in README.md. This script records
the alternate procedure actually used in the authoring container; it requires
an already compiled driver and a matching Lean/mathlib distribution.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import os
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('--frontend', type=Path, required=True)
parser.add_argument('--sysroot', type=Path, required=True)
parser.add_argument('--mathlib', type=Path, required=True)
args = parser.parse_args()
package = Path(__file__).resolve().parent.parent
build = package / '.lake/build/lib/lean'
(build / 'PESS').mkdir(parents=True, exist_ok=True)
(package / 'logs').mkdir(exist_ok=True)
env = os.environ.copy()
env['LEAN_SYSROOT'] = str(args.sysroot.resolve())
search_paths = [build, args.mathlib / '.lake/build/lib/lean']
search_paths.extend(p / '.lake/build/lib/lean'
                    for p in sorted((args.mathlib / '.lake/packages').iterdir()))
env['LEAN_PATH'] = ':'.join(str(p.resolve()) for p in search_paths)
manifest = json.loads((package / 'coverage.json').read_text())
remaining = {item['module']: item['source'] for item in manifest['modules']}
ordered = []
while remaining:
    ready = []
    for module, source in remaining.items():
        dependencies = [line.split()[1] for line in (package / source).read_text().splitlines()
                        if line.startswith('import PESS.')]
        if not any(dependency in remaining for dependency in dependencies):
            ready.append(module)
    if not ready:
        raise SystemExit('Cyclic project imports')
    for module in ready:
        ordered.append((module, remaining.pop(module), 0))
ordered.extend([
    ('PESS', 'PESS.lean', 0),
    ('Audit', 'Audit.lean', 0),
    ('Smoke', 'provenance/controls/Smoke.lean', 0),
    ('Reject', 'provenance/controls/Reject.lean', 1),
])
checks = []
for module, source, expected in ordered:
    src = package / source
    log = package / 'logs' / (module.split('.')[-1] + '.log')
    command = [str(args.frontend.resolve()), str(src), module]
    if module not in {'Audit', 'Smoke', 'Reject'}:
        command.append(str(build / (module.replace('.', '/') + '.olean')))
    started = time.monotonic()
    process = subprocess.run(command, cwd=package, env=env, capture_output=True, text=True)
    log.write_text(process.stdout + process.stderr)
    result = dict(module=module, source=source,
                  source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),
                  command=command,
                  exit_code=process.returncode, expected_exit_code=expected,
                  seconds=round(time.monotonic() - started, 3),
                  log=str(log.relative_to(package)))
    checks.append(result)
    print(f'{module}: exit {process.returncode}; expected {expected}', flush=True)
    if process.returncode != expected:
        print(log.read_text())
        break
report = dict(
    checked_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    invocation='Official Lean 4.19.0 lean_run_frontend through explicit-path driver; trust level 0.',
    standard_lake_commands_executed_here=False,
    frontend_binary_sha256=hashlib.sha256(args.frontend.read_bytes()).hexdigest(),
    libleanshared_sha256=hashlib.sha256((args.sysroot / 'lib/lean/libleanshared.so').read_bytes()).hexdigest(),
    configured_search_paths=search_paths and [str(p.resolve()) for p in search_paths],
    checks=checks,
    all_passed=(len(checks) == len(ordered) and
                all(c['exit_code'] == c['expected_exit_code'] for c in checks)),
)
(package / 'logs/recheck.json').write_text(json.dumps(report, indent=2) + '\n')
if not report['all_passed']:
    raise SystemExit(1)
subprocess.run(['python3', str(package / 'verification/check_audit.py'),
                str(package / 'logs/Audit.log')], check=True)
