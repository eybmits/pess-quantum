"""Elaborate one module with the official Lean frontend at trust level zero.

Dependencies must already have .olean files; this helper never recursively
builds or edits other modules. A successful result is not an axiom audit.
Normal external reproduction should use `lake build` and `lake env lean`.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time

package = Path(__file__).resolve().parent.parent
workspace = package.parent.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('source', type=Path)
parser.add_argument('--module')
parser.add_argument('--frontend', type=Path, default=workspace / 'lean-tools/frontend-driver')
parser.add_argument('--sysroot', type=Path, default=workspace / 'lean-tools/lean-4.19.0-linux')
parser.add_argument('--mathlib', type=Path, default=workspace / 'mathlib4')
parser.add_argument('--no-olean', action='store_true')
args = parser.parse_args()
source = args.source.resolve()
if not source.is_file():
    parser.error(f'No source file: {source}')
if args.module:
    module = args.module
else:
    try:
        module = '.'.join(source.relative_to(package).with_suffix('').parts)
    except ValueError:
        module = source.stem
build = package / '.lake/build/lib/lean'
build.mkdir(parents=True, exist_ok=True)
search = [build, args.mathlib / '.lake/build/lib/lean']
search.extend(p / '.lake/build/lib/lean' for p in sorted((args.mathlib / '.lake/packages').iterdir()) if p.is_dir())
env = os.environ.copy()
env['LEAN_SYSROOT'] = str(args.sysroot.resolve())
env['LEAN_PATH'] = ':'.join(str(p.resolve()) for p in search)
command = [str(args.frontend.resolve()), str(source), module]
if not args.no_olean:
    output = build / (module.replace('.', '/') + '.olean')
    output.parent.mkdir(parents=True, exist_ok=True)
    command.append(str(output))
start = time.monotonic()
process = subprocess.run(command, cwd=package, env=env, capture_output=True, text=True)
sys.stdout.write(process.stdout)
sys.stderr.write(process.stderr)
log_dir = package / 'logs' / 'individual'
log_dir.mkdir(parents=True, exist_ok=True)
log_name = module.replace('.', '_')
(log_dir / (log_name + '.log')).write_text(process.stdout + process.stderr)
(log_dir / (log_name + '.json')).write_text(json.dumps({
    'module': module,
    'source': str(source),
    'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'command': command,
    'LEAN_SYSROOT': env['LEAN_SYSROOT'],
    'LEAN_PATH': env['LEAN_PATH'],
    'exit_code': process.returncode,
    'seconds': round(time.monotonic() - start, 3),
    'backend': 'unmodified Lean 4.19.0 lean_run_frontend via explicit-path embedding driver',
    'trust_level': 0,
    'is_axiom_audit': False,
}, indent=2) + '\n')
raise SystemExit(process.returncode)
