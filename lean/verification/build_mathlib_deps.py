"""Build missing local mathlib/dependency .oleans using the official frontend.

No network access, source edits, or kernel modifications. Existing .oleans are
assumed to match the pinned sources; missing modules are built in dependency
order. Logs and source hashes record every newly elaborated dependency.
"""
from pathlib import Path
import argparse
import datetime
import concurrent.futures
import hashlib
import json
import os
import subprocess
import sys
import time

package = Path(__file__).resolve().parent.parent
workspace = package.parent.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('modules', nargs='+')
parser.add_argument('--frontend', type=Path, default=workspace/'lean-tools/frontend-driver')
parser.add_argument('--sysroot', type=Path, default=workspace/'lean-tools/lean-4.19.0-linux')
parser.add_argument('--mathlib', type=Path, default=workspace/'mathlib4')
parser.add_argument('--list-only', action='store_true')
parser.add_argument('--jobs', type=int, default=1)
args = parser.parse_args()
roots=[args.mathlib.resolve()]
roots += [p.resolve() for p in sorted((args.mathlib/'.lake/packages').iterdir()) if p.is_dir()]
builds=[root/'.lake/build/lib/lean' for root in roots]
search=[package/'.lake/build/lib/lean',*builds,args.sysroot/'lib/lean']
env=os.environ.copy()
env['LEAN_SYSROOT']=str(args.sysroot.resolve())
env['LEAN_PATH']=':'.join(str(p.resolve()) for p in search)
def header_imports(text):
    # Lean permits nested block comments. Imports in documentation examples
    # are not dependencies; stop after the real module header.
    clean=[]; index=0; depth=0
    while index<len(text):
        if text.startswith('/-',index):
            depth+=1;index+=2;continue
        if depth and text.startswith('-/',index):
            depth-=1;index+=2;continue
        if depth:
            if text[index]=='\n':clean.append('\n')
            index+=1;continue
        if text.startswith('--',index):
            end=text.find('\n',index)
            if end<0:break
            index=end;continue
        clean.append(text[index]);index+=1
    imports=[]
    for line in ''.join(clean).splitlines():
        line=line.strip()
        if not line or line=='prelude':continue
        if line.startswith('import '):
            imports.extend(line.split()[1:])
        else:break
    return imports

seen=set(); ordered=[]; dependencies={}
def visit(module):
    if module in seen: return
    seen.add(module)
    rel=Path(module.replace('.','/'))
    if any((b/rel.with_suffix('.olean')).exists() for b in search): return
    source=None
    for root,build in zip(roots,builds):
        candidate=root/rel.with_suffix('.lean')
        if candidate.is_file():
            source=candidate; output=build/rel.with_suffix('.olean'); break
    if source is None: raise RuntimeError(f'Unresolved source or .olean for {module}')
    direct=header_imports(source.read_text())
    for dep in direct: visit(dep)
    dependencies[module]=direct
    ordered.append((module,source,output))
for module in args.modules: visit(module)
print(f'Missing dependency modules: {len(ordered)}',flush=True)
if args.list_only:
    print('\n'.join(m for m,_,_ in ordered)); raise SystemExit(0)
logs=package/'logs/dependencies'; logs.mkdir(parents=True,exist_ok=True)
checks=[]
def compile_one(task):
    module,source,output=task
    output.parent.mkdir(parents=True,exist_ok=True)
    command=[str(args.frontend.resolve()),str(source),module,str(output)]
    started=time.monotonic()
    proc=subprocess.run(command,cwd=args.mathlib,env=env,capture_output=True,text=True)
    name=module.replace('.','_')
    (logs/(name+'.log')).write_text(proc.stdout+proc.stderr)
    result={'module':module,'source':str(source),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'output':str(output),'exit_code':proc.returncode,'seconds':round(time.monotonic()-started,3),'command':command}
    (logs/(name+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    return result,proc.stdout,proc.stderr
remaining={m:(m,s,o) for m,s,o in ordered}
active={}
failed=False
with concurrent.futures.ThreadPoolExecutor(max_workers=max(1,args.jobs)) as pool:
    while remaining or active:
        if not failed:
            for module,task in list(remaining.items()):
                if len(active)>=max(1,args.jobs): break
                if not any(dep in remaining or dep in active.values() for dep in dependencies[module]):
                    active[pool.submit(compile_one,task)]=module
                    del remaining[module]
        if not active:
            if remaining and not failed: raise RuntimeError('Dependency cycle in missing modules')
            break
        done,_=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
        for future in done:
            module=active.pop(future)
            result,stdout,stderr=future.result()
            checks.append(result)
            print(f"{module}: exit {result['exit_code']}",flush=True)
            if result['exit_code']:
                failed=True
                sys.stdout.write(stdout);sys.stderr.write(stderr)
report={'checked_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'requested_modules':args.modules,'checks':checks,'all_passed':len(checks)==len(ordered) and all(c['exit_code']==0 for c in checks),'backend':'unmodified official lean_run_frontend, trust level 0','jobs':args.jobs}
(logs/('build_'+ '_'.join(m.replace('.','_') for m in args.modules)+'.json')).write_text(json.dumps(report,indent=2)+'\n')
raise SystemExit(0 if report['all_passed'] else 1)
