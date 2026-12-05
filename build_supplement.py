"""Pack the supplementary material for the anonymous ICALP submission.

    build/PESS_ICALP_supplement.zip

The archive holds supplement/ without caches and system files, with fixed timestamps, so that
the same files give the same archive. The script fails if a file name or the text of a file
matches an identifying pattern, with the same patterns as the check of the ICALP build.
"""
from pathlib import Path
import json
import sys
import zipfile

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / 'checks'))
from document_utils import anonymity_findings  # noqa: E402

source, target = root / 'supplement', root / 'build' / 'PESS_ICALP_supplement.zip'
skipped_parts, skipped_names, skipped_suffixes = {'__pycache__', '.lake', '.git'}, {'.DS_Store'}, {'.pyc', '.olean', '.ilean'}
files = sorted(path for path in source.rglob('*')
               if path.is_file() and not skipped_parts & set(path.relative_to(source).parts)
               and path.name not in skipped_names and path.suffix not in skipped_suffixes)

leaks = {}
for path in files:
    name = path.relative_to(source).as_posix()
    found = set(anonymity_findings(name))
    try:
        found |= set(anonymity_findings(path.read_text(encoding='utf-8')))
    except UnicodeDecodeError:
        found.add('binary_file_not_scanned')
    if found:
        leaks[name] = sorted(found)
if leaks:
    raise SystemExit('Not packed, identifying text or unscanned files:\n' + json.dumps(leaks, indent=2))

target.parent.mkdir(exist_ok=True)
with zipfile.ZipFile(target, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
    for path in files:
        info = zipfile.ZipInfo('supplement/' + path.relative_to(source).as_posix(), date_time=(1980, 1, 1, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = (0o755 if path.stat().st_mode & 0o111 else 0o644) << 16
        archive.writestr(info, path.read_bytes())

print(json.dumps({'zip': str(target.relative_to(root)), 'files': len(files), 'bytes': target.stat().st_size,
                  'anonymous_identifier_scan': 'PASS'}, indent=2))
