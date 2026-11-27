from pathlib import Path
import re,json,subprocess,hashlib,os,time
HERE=Path(__file__).resolve().parent;WS=HERE/'pa196';PKG=Path(r'C:\Users\glaze\Documents\Codex\2026-11-02\lo\formalization\z-in-q\.lake\packages');LEAN=Path(r'C:\Users\glaze\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe');manifest=json.loads((WS/'lake-manifest.json').read_text());cache=[]
for p in manifest['packages']:
 d=PKG/p['name'];entry={'name':p['name'],'expected_rev':p.get('rev'),'directory_exists':d.is_dir()}
 if d.is_dir():
  r=subprocess.run(['git','-C',str(d),'rev-parse','HEAD'],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True);entry['actual_rev']=r.stdout.strip();entry['exact_pin']=entry['actual_rev']==p.get('rev');entry['compiled_directory']=(d/'.lake/build/lib/lean').is_dir()
 cache.append(entry)
roots=[WS,WS/'vendor/Foundation'];project={}
for root in roots:
 for p in root.rglob('*.lean'):
  if root==WS and 'vendor' in p.relative_to(root).parts:continue
  project['.'.join(p.relative_to(root).with_suffix('').parts)]=p
imports={}
for n,p in project.items():
 vals=[]
 for line in p.read_text(encoding='utf-8-sig').splitlines():
  m=re.match(r'^\s*(?:(?:public|meta)\s+)*import\s+(.+)',line)
  if m:vals.extend(x for x in m.group(1).split('--',1)[0].split()if re.match(r'^[A-Za-z_][A-Za-z_0-9.]*$',x))
 imports[n]=vals

def closure(targets):
 seen=set();external=set();order=[]
 def visit(n):
  if n in seen:return
  seen.add(n)
  if n not in project:external.add(n);return
  for x in imports[n]:visit(x)
  order.append(n)
 for n in targets:visit(n)
 return {'targets':targets,'project_module_count':sum(not n.startswith('Foundation.')for n in order),'foundation_module_count':sum(n.startswith('Foundation.')for n in order),'external_module_count':len(external),'external_missing_oleans':[n for n in sorted(external) if not any((p/'.lake/build/lib/lean'/Path(*n.split('.'))).with_suffix('.olean').is_file()for p in PKG.iterdir()if p.is_dir()) and not(LEAN.parents[1]/'lib/lean'/Path(*n.split('.'))).with_suffix('.olean').is_file()],'topological_order':order,'external':sorted(external)}
weak=closure(['Foundation.FirstOrder.Arithmetic.Q.Basic','Foundation.FirstOrder.Arithmetic.Exponential.Log','M6PA.Theory']);endpoint=closure(['PA196.Independence']);report={'workspace':str(WS),'source_pin':subprocess.check_output(['git','-C',str(WS),'rev-parse','HEAD'],text=True).strip(),'lean':str(LEAN),'lean_version':subprocess.check_output([str(LEAN),'--version'],text=True).strip(),'package_cache':str(PKG),'cache':cache,'weak_theory':weak,'pa196_endpoint':endpoint}
(HERE/'readiness.json').write_text(json.dumps(report,indent=2)+'\n')
for key in ['weak_theory','pa196_endpoint']:print(key,json.dumps({k:v for k,v in report[key].items()if k not in ('topological_order','external')},indent=2))
print('cache',json.dumps(cache,indent=2))
probe=HERE/'CacheProbe.lean';probe.write_text('import Mathlib.Data.Nat.Basic\n#check Nat.add_comm\n')
env=dict(os.environ);env['LEAN_PATH']=';'.join(str(p/'.lake/build/lib/lean')for p in PKG.iterdir()if p.is_dir());start=time.monotonic();result=subprocess.run([str(LEAN),'-j1','-M4096',str(probe)],cwd=HERE,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=90)
r={'command':[str(LEAN),'-j1','-M4096',str(probe)],'exit_code':result.returncode,'seconds':time.monotonic()-start,'output':result.stdout,'no_dependency_rebuild':True,'source_sha256':hashlib.sha256(probe.read_bytes()).hexdigest()};(HERE/'cache-probe.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
