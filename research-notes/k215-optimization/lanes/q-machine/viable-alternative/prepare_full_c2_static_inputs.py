"""Static input-path discovery; does not execute readers or proof checkers."""
from pathlib import Path
from collections import defaultdict,deque
import ast,hashlib,json,re,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];START=time.monotonic()
roots=[W/'lanes/q-machine/viable-alternative/review_full_c2_remote.py',W/'lanes/logical-basis/bb195-metatheory/check-whole-u-free27-application-independent.py']
folders=[W/'lanes'/n for n in('q-machine/viable-alternative','logical-basis/bb195-metatheory','k-schema/viable-alternative','equality-seed/full-q-n-calculus','k214-lean','efa-lean','pra-lean')]
folders.append(W/'review')
index=defaultdict(list)
for d in folders:
 for p in d.rglob('*'):
  if p.is_file()and p.suffix in('.py','.json','.txt'):index[p.name].append(p)
filepat=re.compile(r'(?:[A-Za-z0-9_.-]+[/\\])*[A-Za-z0-9_.-]+\.(?:py|json|txt)')
q=deque((p,None)for p in roots);seen={};edges=[];ambiguities=[];missing=[]
# These files are parsed solely for function definitions, never executed as scripts.
leafcode={'review_native_implication_transport.py','check-native-actual-c2-constant-edge-independent.py'}
# Exact source-only extraction markers used by pinned independent readers.
markers={'review_deep_reverse_u_ps_gamma3.py':'D=lambda','review_c1_p_outer_and_guards.py':'# Independently rebuild old/canonical Well'}
def strings(x):
 if isinstance(x,str):yield x
 elif isinstance(x,dict):
  for k,v in x.items():
   if k not in('terms','templates','proof'):yield from strings(v)
 elif isinstance(x,list):
  for v in x:yield from strings(v)
def resolve(s,base):
 parts=s.replace('\\','/');p=W/parts
 if p.is_file():return[p]
 p=base/parts
 if p.is_file():return[p]
 return index.get(Path(parts).name,[])
while q:
 p,parent=q.popleft();p=p.resolve()
 if p in seen:continue
 raw=p.read_bytes();assert len(raw)<=3*1048576
 seen[p]={'path':p.relative_to(W).as_posix(),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
 vals=[]
 if p.suffix=='.py'and p.name not in leafcode:
  text=raw.decode('utf-8-sig')
  if p.name in markers:text=text.split(markers[p.name])[0]
  else:
   # All normal independent consumers stop before their negative suites.
   for marker in('\nnegative=[]',';negative=[]','\nneg=[]',';neg=[]'):
    if marker in text:text=text.split(marker)[0];break
  try:tree=ast.parse(text)
  except SyntaxError:tree=ast.parse(raw.decode('utf-8-sig'))
  vals=[n.value for n in ast.walk(tree)if isinstance(n,ast.Constant)and isinstance(n.value,str)]
 elif p.suffix=='.json':vals=list(strings(json.loads(raw)))
 for v in vals:
  for match in filepat.findall(v):
   targets=resolve(match,p.parent)
   if len(targets)==1:
    dest=targets[0].resolve();edges.append({'from':p.relative_to(W).as_posix(),'to':dest.relative_to(W).as_posix(),'literal':match});q.append((dest,p))
   elif len(targets)>1:ambiguities.append({'from':p.relative_to(W).as_posix(),'literal':match,'matches':[x.relative_to(W).as_posix()for x in targets]})
   else:missing.append({'from':p.relative_to(W).as_posix(),'literal':match})
 assert time.monotonic()-START<25
report={'status':'STATIC_DEPENDENCY_CANDIDATES_NOT_PROOF_EVIDENCE','roots':[p.relative_to(W).as_posix()for p in roots],'files':sorted(seen.values(),key=lambda v:v['path']),'edges':edges,'ambiguities':ambiguities,'unresolved_literals':missing,'files_count':len(seen),'bytes':sum(v['bytes']for v in seen.values()),'seconds':time.monotonic()-START}
with(OWN/'full-c2-static-input-candidates.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k not in('files','edges','unresolved_literals')},indent=2));print('UNRESOLVED',len(missing));print('PYTHON FILES',[v['path']for v in seen.values()if v['path'].endswith('.py')])
