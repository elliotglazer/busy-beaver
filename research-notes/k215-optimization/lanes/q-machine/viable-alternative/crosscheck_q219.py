"""Independent Q219 package-binding and rooted table isomorphism check."""
from pathlib import Path
from collections import deque,Counter
import json,hashlib,datetime
H=Path(__file__).resolve().parent;W=H.parents[2];P=H/'q-full219';A=H/'allocation-cadj-ER-conjunct'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
artifact=P/'artifact.json';manifest=json.loads(artifact.read_text());runtime=json.loads((A/'runtime.json').read_text());startup=json.loads((A/'startup.json').read_text())
def parse(path):
 out={}
 for line in path.read_text().splitlines():
  if line.startswith('#'):continue
  q,b,w,d,n=line.split();k=int(q),int(b);v=int(w),d,int(n)
  assert k not in out and k[1]in[0,1]and v[0]in[0,1]and d in['L','R'];out[k]=v
 assert all((q,b)in out for q,_ in out for b in[0,1])
 return out
N=parse(P/'machine.native.tm');D=parse(P/'machine.tm')
assert len(N)==len(D)==438
mp={74:0,254:219};inverse={0:74,219:254};todo=deque([74]);seen=set();edges=0
while todo:
 q=todo.popleft()
 if q in seen:continue
 seen.add(q)
 for b in[0,1]:
  nw,nd,nr=N[q,b];dw,dd,dr=D[mp[q],b];assert(nw,nd)==(dw,dd)
  if nr in mp:assert mp[nr]==dr
  else:
   assert dr not in inverse;mp[nr]=dr;inverse[dr]=nr
  if nr!=254:todo.append(nr)
  edges+=1
assert seen=={q for q,b in N}and {mp[q]for q in seen}==set(range(219))and edges==438
assert sha(P/'machine.native.tm')==manifest['native_sha256']==sha(A/'candidate.native.tm')
assert sha(P/'machine.tm')==manifest['dense_sha256']
assert sha(P/'source.sites.json')==manifest['source_sha256']==sha(H/'cadj-ER-conjunct-only.sites.json')
assert (P/'startup.json').read_bytes()==(A/'startup.json').read_bytes()
for f in manifest['files']:
 p=Path(f['path']);assert p.is_file()and p.stat().st_size==f['bytes']and sha(p)==f['sha256'],str(p)
source=json.loads((P/'source.sites.json').read_text());ops=Counter(r[1]for r in source);expected=sum(2 if r[1]=='CD'else 1 for r in source)
assert len(source)==4702 and expected==6109
assert runtime['status']=='PASS'and not runtime['failures']and not runtime['native_box_mismatches']
assert runtime['cases_checked']==runtime['expected_cases']==manifest['runtime_cases']==expected
assert runtime['states']==manifest['states']==219 and runtime['frame_gap_constant']==64
for r in[runtime,startup]:assert r['source_sha256']==manifest['source_sha256']and r['table_sha256']==manifest['native_sha256']
assert runtime['checker_sha256']==sha(W/'lanes/pra-machine/check_pra_runtime64.py')
assert runtime['runtime_sha256']==sha(W/'lanes/formula-encoding/pa196-backend/runtime_footprint.py')
f=startup['final_frame'];assert startup['status']=='PASS_FRESH_FULL_Q_STARTUP'and startup['steps']==128704 and startup['no_prior_AX_execution']
assert f['site']==50 and f['gap_marker']==77 and f['logical_registers']==[4,0,0,0,0,0,0,0,0]and len(f['physical_file'])==66
r={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS','scope':'Independent parsing and simultaneous rooted BFS proves all438 native/dense transition correspondences. Complete existing runtime receipt/source/checker binding checked; no repeated symbolic run or kernel theorem claimed.','artifact_sha256':sha(artifact),'native_sha256':manifest['native_sha256'],'dense_sha256':manifest['dense_sha256'],'source_sha256':manifest['source_sha256'],'working_state_pairs':len(seen),'transition_pairs':edges,'pinned_files_checked':len(manifest['files']),'source_op_counts':dict(ops),'runtime_case_count_derived_from_source':expected,'runtime_receipt_sha256':sha(A/'runtime.json'),'startup_receipt_sha256':sha(A/'startup.json'),'checker_sha256':sha(Path(__file__))}
(H/'q219-package-crosscheck.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
