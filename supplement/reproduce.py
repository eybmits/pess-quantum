"""Replay inspected supplement checks without modifying the supplied package.

The default profile bounds the more expensive experiments. --full requests the
complete advertised numerical schedule (about half an hour or more).
Every subprocess exit and the C violation counter is checked. Lean replay is
optional and requires an explicit path to the pinned 4.24.0 executable.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_log(name, log):
    if name.startswith('stability_exhaustive'):
        violations = re.findall(r'violations=(\d+)', log)
        assert violations == ['0'], (name, violations)
    if name == 'stability_search':
        family = re.findall(r'k=\s*(\d+) n=\s*\d+\s+A=\s*(\d+) \(6\*2\^k-5=\s*(\d+)\)\s+D=\s*(\d+) \(4\*2\^k-3=\s*(\d+)\)\s+F=(\d+)', log)
        assert len(family) == 16, family
        assert all(int(a) == int(aa) == 6*2**int(k)-5 and int(d) == int(dd) == 4*2**int(k)-3 and int(f) == 1
                   for k,a,aa,d,dd,f in family)
    if name == 'sampler_check':
        error = re.search(r'\(g\).* = ([0-9.e+-]+)', log)
        assert error and float(error[1]) < 1e-9, log


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--lean', type=Path)
    args = parser.parse_args()
    dest = (args.output or Path(tempfile.mkdtemp(prefix='pess-supplement-replay-'))).resolve()
    dest.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((ROOT/'supplied_manifest.json').read_text())
    for name, expected in manifest['files'].items():
        assert sha(ROOT/'supplied'/name) == expected, f'Modified supplied file: {name}'
    work = dest/'work'
    if work.exists():
        raise RuntimeError('Use a fresh output directory: work already exists')
    shutil.copytree(ROOT/'supplied', work)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
    records = []

    def run(name, command, *, timeout=600, kind='assertion checks'):
        started = time.monotonic()
        result = subprocess.run(command, cwd=work, capture_output=True, text=True,
                                env=env, timeout=timeout)
        log = result.stdout + result.stderr
        (dest/(name+'.txt')).write_text(log)
        if result.returncode:
            raise RuntimeError(f'{name} failed with exit {result.returncode}; see {dest/name}.txt')
        validate_log(name, log)
        return {'name': name, 'status': 'PASS', 'command': command,
                'kind': kind, 'exit_code': result.returncode,
                'elapsed_seconds': round(time.monotonic()-started, 3),
                'log': name+'.txt', 'log_sha256': sha(dest/(name+'.txt'))}

    for program in ('stability_exhaustive', 'stability_search'):
        records.append(run('compile_'+program, ['cc', '-O2', '-o', 'code/'+program,
                          'code/'+program+'.c', '-lm'], kind='C compilation'))
    jobs = [('structure_check', [sys.executable, 'code/structure_check.py',
                                '60000' if args.full else '1000'], 'assertion checks'),
            ('sampler_check', [sys.executable, 'code/sampler_check.py'], 'assertions and numerical diagnostics'),
            ('dense_moments_check', [sys.executable, 'code/dense_moments_check.py'], 'enumerated moments with floating-point arithmetic')]
    if args.full:
        jobs += [('dense_bin_check', [sys.executable, 'code/dense_bin_check.py'], 'numerical diagnostics')]
        configurations = [(4,120),(5,70),(6,44),(7,48),(8,22)]
        for lo, hi, trials, rho, kx, pscale in [(5,8,40,4.0,1,1),(9,10,30,4.0,1,1),(5,9,40,1.0,4,.5)]:
            jobs.append((f'avgcase_{lo}_{hi}_{rho}', [sys.executable, 'code/avgcase_tree.py',
                        *map(str,(lo,hi,trials,rho,kx,pscale))], 'exploratory diagnostic; no theorem claimed'))
    else:
        configurations = [(6,24)]
        jobs += [('dense_bin_bounded', [sys.executable, '-c',
                  'import sys; sys.path.insert(0,"code"); import dense_bin_check as d; '
                  'd.run(12,5); d.run(14,5); d.moments(12,8); d.moments(14,16)'], 'reduced-size numerical diagnostic'),
                 ('avgcase_bounded', [sys.executable, 'code/avgcase_tree.py', '3','4','6','4.0','1'], 'reduced exploratory diagnostic; no theorem claimed')]
    for n, upper in configurations:
        jobs.append((f'stability_exhaustive_{n}_{upper}', ['code/stability_exhaustive',str(n),str(upper)], 'finite C checks with explicit zero-violation parsing'))
    jobs.append(('stability_search', ['code/stability_search','120' if args.full else '3','11'], 'explicit family and time-limited exploratory search'))
    with ThreadPoolExecutor(max_workers=2) as pool:
        pending = [pool.submit(run, name, command, timeout=3600 if args.full else 600, kind=kind)
                   for name, command, kind in jobs]
        for result in pending:
            records.append(result.result())
    lean = {'status': 'NOT_RUN', 'required_version': '4.24.0', 'fresh_kernel_run': False}
    if args.lean:
        executable = args.lean.resolve()
        version = subprocess.check_output([str(executable),'--version'], text=True).strip()
        assert 'version 4.24.0' in version, version
        record = run('lean_check', [str(executable),'lean/PessStructure.lean'], kind='fresh Lean kernel compilation and printed axiom audit')
        audit = (dest/'lean_check.txt').read_text()
        assert 'sorryAx' not in audit
        entries = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", audit)
        assert len(entries) == 10, entries
        allowed = {'propext', 'Classical.choice', 'Quot.sound'}
        assert all(set(x.strip() for x in ax.split(',') if x.strip()) <= allowed for _, ax in entries)
        records.append(record)
        lean = {'status':'PASS','required_version':'4.24.0','version':version,
                'fresh_kernel_run':True,'audited_endpoints':len(entries)}
    report = {'status':'PASS', 'profile':'full' if args.full else 'bounded',
              'supplied_files_verified':len(manifest['files']), 'checks':records, 'lean':lean,
              'scope':'Finite structural assertions and numerical diagnostics; no quantum circuit simulation, universal correctness proof or new asymptotic result. Original supplied files and logs are preserved unchanged.'}
    (dest/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
