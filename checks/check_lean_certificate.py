"""Read-only consistency checks on supplied Lean evidence; does not invoke Lean."""
from pathlib import Path
import argparse,hashlib,json,re,collections
BASE=Path(__file__).resolve().parents[1]
ROOT=BASE/'formalization/verified'
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--write-report', action='store_true')
args=parser.parse_args()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def uncomment(s):
 out=[];i=0;depth=0
 while i<len(s):
  if s.startswith('/-',i):depth+=1;i+=2
  elif depth and s.startswith('-/',i):depth-=1;i+=2
  elif depth:
   if s[i]=='\n':out.append('\n')
   i+=1
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:out.append(s[i]);i+=1
 assert depth==0
 return ''.join(out)
assert sha(ROOT/'MANIFEST.json')=='ffa0c493076cfaf65c5cd1cd7c2c31e7fddb4b0de33e18383390ff5e050914b3'
manifest=json.loads((ROOT/'MANIFEST.json').read_text())
audit=json.loads((ROOT/'verification/audit.json').read_text())
status=json.loads((ROOT/'STATUS.json').read_text())
entries=manifest['files'];paths=[e['path'] for e in entries]
assert len(paths)==len(set(paths))==1165
all_files={str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file()}
assert all_files==set(paths)|{'MANIFEST.json'}
for e in entries:
 p=ROOT/e['path'];assert p.resolve().is_relative_to(ROOT.resolve())
 assert p.stat().st_size==e['bytes'] and sha(p)==e['sha256'],e['path']
for name,digest in audit['source_snapshot'].items():assert sha(ROOT/name)==digest,name
assert status['audit_report_sha256']==sha(ROOT/'verification/audit.json')
assert audit['status']=='PASS' and audit['source_digests_stable'] is True
assert audit['unexpected_axioms']==[]
local_sources={str(p.relative_to(ROOT)):p for d in ['PESS','QuantumAlg'] for p in (ROOT/d).rglob('*.lean')}
assert len(local_sources)==572
project_theorems=0
imports={};shortcuts=[]
for relative,p in local_sources.items():
 source=uncomment(p.read_text())
 if re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool)\b',source):shortcuts.append(relative)
 module=relative[:-5].replace('/','.')
 imports[module]=set(re.findall(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z_0-9.\']*)',source))
 if relative.startswith('PESS/'):
  project_theorems+=len(re.findall(r'(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected)\s+)*(?:theorem|lemma)\s+',source))
assert not shortcuts,shortcuts
assert project_theorems==3549==audit['source_project_theorem_count']
modules=set(imports)
assert modules==set(audit['audited_modules'])
assert len([n for n in modules if n.startswith('PESS.')])==327
assert len([n for n in modules if n.startswith('QuantumAlg.')])==245
assert set(audit['compiled_modules'])==modules|{'PESS'}
for mod,entry in audit['compiled_modules'].items():
 rel=mod.replace('.','/')+'.lean'
 assert entry['source_sha256']==sha(ROOT/rel),mod
 assert entry['command']==['lake','env','lean','-j2',rel,'-o','.lake/build/lib/lean/'+mod.replace('.','/')+'.olean','-i','.lake/build/lib/lean/'+mod.replace('.','/')+'.ilean','-c','.lake/build/ir/'+mod.replace('.','/')+'.c'],mod
 assert (ROOT/entry['log']).is_file()
 log=(ROOT/entry['log']).read_text()
 assert not re.search(r'(?im)(^error:|\berror:|uses sorryAx|declaration uses [\"\u2018\u2019\x27]?sorry)',log),mod
 if mod!='PESS':assert set(audit['local_import_dependencies'][mod])==imports[mod]&(modules|{'PESS'}),mod
build=(ROOT/'verification/build.log').read_text()
compiled=re.findall(r'^Compiled \[(\d+)/573\] (\S+) \(',build,re.M)
assert len(compiled)==573
assert [int(i) for i,_ in compiled]==list(range(1,574))
assert {n for _,n in compiled}==modules|{'PESS'}
done=set()
for _,mod in compiled:
 assert set(audit['local_import_dependencies'][mod])<=done,mod
 done.add(mod)
axioms=(ROOT/'verification/axioms.log').read_text()
actual={};audited=[];allowed={'propext','Classical.choice','Quot.sound'}
for line in axioms.splitlines():
 if line.startswith('AXIOM_AUDIT_MODULE\t'):audited.append(line.split('\t',1)[1])
 elif line.startswith('AXIOM_AUDIT\t'):
  _,mod,name,deps=line.split('\t',3)
  assert name not in actual,name
  dep=sorted(x for x in deps.split(',') if x)
  assert set(dep)<=allowed,(name,dep)
  actual[name]={'module':mod,'axioms':dep}
assert len(audited)==len(set(audited))==572 and set(audited)==modules
assert actual==audit['declaration_axioms']
assert len(actual)==22256
assert re.findall(r'^AXIOM_AUDIT_COMPLETE\t(\d+)$',axioms,re.M)==['22256']
assert collections.Counter(x['module'] for x in actual.values())==audit['declarations_by_module']
endpoints=['PESS.NativeIntegerExecution.end_to_end','PESS.NativeBinaryExecution.run_specification']
assert all(n in actual for n in endpoints)
# Regeneration of the aggregate import/audit text must be byte-identical.
project=sorted(p for p in (ROOT/'PESS').rglob('*.lean'))
vendor=sorted(p for p in (ROOT/'QuantumAlg').rglob('*.lean'))
names=lambda ps:['.'.join(p.relative_to(ROOT).with_suffix('').parts) for p in ps]
aggregate='module\n\n'+'\n'.join('public import '+n for n in names(project))+'\n'
assert aggregate==(ROOT/'PESS.lean').read_text()
audit_source=(ROOT/'AuditEnvironment.lean').read_text().replace('\nimport PESS\n','\nimport PESS\n'+''.join('import all '+n+'\n' for n in names(project)+names(vendor)))
assert audit_source==(ROOT/'Audit.lean').read_text()
assert status['manuscript_sha256']==sha(BASE/'history/2026-10-26-before-lean-note/PESS_Complete_Paper.pdf')
result={'status':'PASS_RECORDED_EVIDENCE_CONSISTENCY','fresh_lean_kernel_run':False,'recorded_build_time_utc':audit['checked_utc'],'input_zip_sha256':'ccbcc25e79451035c600989eceb1922f54e9e5fcbe2221d5024e8206aac35e2e','input_manifest_sha256':sha(ROOT/'MANIFEST.json'),'files_verified':1165,'source_snapshot_files_verified':len(audit['source_snapshot']),'project_modules':327,'vendored_modules':245,'recorded_compiler_targets_verified':573,'project_theorem_declarations':project_theorems,'recorded_declaration_axioms_verified':len(actual),'recorded_allowed_axioms':sorted(allowed),'recorded_endpoint_axioms':{n:actual[n] for n in endpoints},'source_shortcut_scan':'PASS','aggregate_and_audit_regeneration_match':True,'preserved_pre_note_manuscript_matches_recorded_source_sha256':True,'pinned_toolchain':'leanprover/lean4:v4.35.0','pinned_mathlib':'56a005855ea17e0b0958f73ec801ae140b0a1679','fresh_build_status':'NOT_RUN_BY_THIS_CHECK','scope':'All supplied file hashes, source inventories, dependency-order build records and transitive-axiom logs agree. These checks inspect recorded evidence and do not authenticate or rerun the compiler, verify theorem meaning, or establish physical resource costs.'}
if args.write_report:
 (BASE/'checks/lean_certificate.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='recorded_endpoint_axioms'},indent=2))
