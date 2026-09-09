"""Build the explicit-path driver against an unmodified Lean distribution.

This does not patch Lean or substitute a proof checker. It links the bundled
driver source to the supplied distribution's official frontend and kernel.
For ordinary reproduction, prefer the pinned Lake workflow in README.md.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess

package = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--sysroot', type=Path, required=True)
parser.add_argument('--output', type=Path, required=True)
parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
args = parser.parse_args()
root, output = args.sysroot.resolve(), args.output.resolve()
source = package / 'provenance/frontend_driver.c'
library = root / 'lib/lean/libleanshared.so'
if not library.is_file():
    parser.error(f'This Linux build helper requires {library}')
output.parent.mkdir(parents=True, exist_ok=True)
# PIC is required: a COPY relocation for Lean's initialized Options global
# would give the driver a distinct, uninitialized global in this distribution.
command = [args.cc, '-O2', '-fPIC', '-I' + str(root / 'include'), str(source),
           '-L' + str(library.parent), '-Wl,-rpath,' + str(library.parent),
           '-lleanshared', '-o', str(output)]
subprocess.run(command, check=True)
report = {'command': command, 'driver_source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
          'driver_binary_sha256': hashlib.sha256(output.read_bytes()).hexdigest(),
          'libleanshared_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
          'scope': 'Build provenance only; run rebuild_frontend.py for theorem checks.'}
(package / 'logs/frontend_build.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
