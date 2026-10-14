"""Check repository integrity and evidence; this does not rerun Lean.

--write-manifest refreshes only package hashes, never proof-check evidence.
Run after intentional edits, then review and commit SHA256SUMS with the files.
"""
from pathlib import Path
from urllib.parse import unquote, urlsplit
import argparse
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--write-manifest', action='store_true')
args = parser.parse_args()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_files():
    result = subprocess.run(
        ['git', 'ls-files', '--cached', '--others', '--exclude-standard', '-z'],
        cwd=ROOT, capture_output=True, check=True)
    return sorted({n for n in result.stdout.decode().split('\0')
                   if n and n != 'SHA256SUMS' and (ROOT/n).is_file()})


manifest = ROOT/'SHA256SUMS'
if args.write_manifest:
    names = git_files()
    manifest.write_text(''.join(f'{digest(ROOT/n)}  {n}\n' for n in names))

entries = {}
for line in manifest.read_text().splitlines():
    expected, name = line.split('  ', 1)
    assert re.fullmatch(r'[0-9a-f]{64}', expected), name
    assert name not in entries, f'Duplicate manifest entry: {name}'
    path = ROOT/name
    assert path.resolve().is_relative_to(ROOT), f'Outside repository: {name}'
    assert path.is_file(), f'Missing file: {name}'
    assert not path.is_symlink(), f'Unexpected symlink: {name}'
    assert digest(path) == expected, f'Stale package hash: {name}; review edits, then make manifest'
    assert not any(part in {'.git', '.lake', '.venv', '__pycache__', 'dist'}
                   for part in Path(name).parts), f'Generated/private directory: {name}'
    assert Path(name).suffix not in {'.zip', '.olean', '.ilean', '.pem', '.key', '.pyc'}, name
    assert not Path(name).name.startswith('.env'), name
    assert path.stat().st_size < 10 * 1024 * 1024, f'Unexpected large file: {name}'
    entries[name] = expected

# A clean clone must not silently omit files from the package manifest.
if (ROOT/'.git').exists():
    assert set(git_files()) == set(entries), 'Manifest inventory differs from repository files'

proof = json.loads((ROOT/'lean/verification_current.json').read_text())
for name, expected in proof['proof_input_sha256'].items():
    assert digest(ROOT/'lean'/name) == expected, f'Stale Lean evidence: {name}; rerun proof checks'
assert proof['end_to_end_algorithm_verified'] is False
assert proof['total_named_component_theorems'] == 340

links = 0
for name in entries:
    if not name.endswith('.md'):
        continue
    path = ROOT/name
    for target in re.findall(r'\]\(([^)\n]+)\)', path.read_text()):
        target = target.strip().strip('<>')
        if urlsplit(target).scheme or target.startswith('#'):
            continue
        relative = unquote(target.split('#', 1)[0])
        if not relative:
            continue
        assert (path.parent/relative).exists(), f'Broken link in {name}: {target}'
        links += 1

report = json.loads((ROOT/'checks/submission_revision.json').read_text())
for name, expected in report['pdf_sha256'].items():
    assert digest(ROOT/'build'/name) == expected, f'Stale document validation: {name}'
fidelity = json.loads((ROOT/'checks/selected_source_fidelity.json').read_text())
for name, evidence in fidelity['sections'].items():
    assert digest(ROOT/name) == evidence['current_sha256'], f'Stale selected-source comparison: {name}'
print(json.dumps({'status': 'PASS', 'manifest_files': len(entries),
                  'local_markdown_links': links,
                  'current_proof_inputs_match': len(proof['proof_input_sha256']),
                  'selected_source_records_match': len(fidelity['sections']),
                  'reviewed_pdf_hashes_match': True,
                  'scope': 'Integrity and recorded evidence, not fresh Lean or scientific clearance.'},
                 indent=2))
