#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean > audit-output.txt
python3 verification/check_audit.py audit-output.txt
lake env lean provenance/controls/Smoke.lean > smoke-output.txt
if lake env lean provenance/controls/Reject.lean > reject-output.txt 2>&1; then
  printf '%s\n' 'FAIL: the intentionally false control was accepted.' >&2
  exit 1
fi
python3 - <<'PY'
from pathlib import Path
smoke = Path('smoke-output.txt').read_text()
reject = Path('reject-output.txt').read_text()
assert "'smoke' does not depend on any axioms" in smoke, smoke
assert "tactic 'rfl' failed" in reject and '0 = 1' in reject, reject
print('PASS: positive control accepted and false-statement control rejected for the expected reason.')
PY
printf '%s\n' 'PASS: listed component theorems and axiom audit.'
printf '%s\n' 'SCOPE: no complete end-to-end PESS algorithm theorem is certified.'
