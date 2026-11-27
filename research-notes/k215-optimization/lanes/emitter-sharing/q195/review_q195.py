"""Independent Q195 packaging/patch/prefix audit; no full runtime/startup replay."""
from pathlib import Path
import sys,json,hashlib,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
pkg=L/'formula-encoding/q195/q195-binary-unguarded';a=json.loads((pkg/'artifact.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
src=pkg/'source.sites.json';native=pkg/'machine.native.tm';dense=pkg/'machine.tm'
assert sha(src)==a['source_sha256']=='9ce76bc3a739a7e655d5bcccf7646085fba8ad7f3049b4c13f5161afb7d67b33'
assert sha(native)==a['native_sha256']=='3a4b850342494d2670744e0e57d9ee0109b9a1d732f2dcf01c2b365f0bf86699'
assert sha(dense)==a['dense_sha256']=='a3c87ebe67b89905e62ea4902a3db1623271e6ee5104a762785e25c6ac593257'
for ref in a['references']:assert sha(Path(ref['path']))==ref['sha256'],ref

def parse(p):
 out={}
 for line in p.read_text().splitlines():
  if line.startswith('#'):continue
  q,b,w,d,z=line.split();key=int(q),int(b);assert key not in out and d in('L','R')
  assert int(b)in(0,1)and int(w)in(0,1)
  out[key]=(int(w),1 if d=='R'else-1,int(z))
 return out
T=parse(native);D=parse(dense);labels=[74]+sorted({q for q,b in T}-{74});assert len(labels)==195 and 254 not in labels
assert set(T)=={(q,b)for q in labels for b in(0,1)} and set(D)=={(q,b)for q in range(195)for b in(0,1)}
mapping=dict(enumerate(labels));mapping[195]=254
for(q,b),(w,d,z)in D.items():assert T[mapping[q],b]==(w,d,mapping[z])
reach={74};todo=[74]
for q in todo:
 for b in(0,1):
  z=T[q,b][2]
  if z!=254 and z not in reach:reach.add(z);todo.append(z)
assert reach==set(labels)
parent=L/'q-machine/binary-unguarded-allocation/candidate.native.tm';P=parse(parent)
fold=L/'formula-encoding/q195/unguarded-529-535-0-552/candidate.native.tm';F=parse(fold)
assert sha(parent)==a['native_changes'][0]['parent_sha256'] and sha(fold)==a['native_changes'][0]['result_sha256']==a['native_changes'][1]['parent_sha256']
def patch(pr,drop,keep,key,action):
 out={(q,b):(w,d,keep if z==drop else z)for(q,b),(w,d,z)in pr.items()if q!=drop};out[key]=action;return out
assert patch(P,535,529,(529,0),(0,-1,552))==F
assert patch(F,139,122,(122,0),(0,1,45))==T
assert T[122,0]==F[139,0] and T[122,1]==F[139,1]
rows=json.loads(src.read_text());tree=e.s.tree(rows);assert e.s.metrics(tree)==a['source_metrics']
assert e.s.graph_intervals(rows)==e.s.graph_arithmetic(rows)[0]
# Reconstruct every internal decoder entry on concrete finite code prefix tapes.
def internal(q,p=''):
 if not e.s.leaf(q):
  yield p,q
  yield from internal(q[0],p+'0');yield from internal(q[1],p+'1')
def entry(table,path):
 tape={-1:1,**{i:int(x)for i,x in enumerate(path)}};before=dict(tape);q=84;h=0
 for _ in range(10000):
  if h==len(path):assert tape==before;return q
  assert h in tape and(q,tape[h])in table
  w,d,q=table[q,tape[h]];tape[h]=w;h+=d
 raise AssertionError('Decoder prefix exceeded bounded trace')
prefixcount=0;leafcount=0;normalized_sites=[]
for p,n in internal(tree):
 q0=entry(P,p);q1=entry(T,p);assert q1==({535:529,139:122}.get(q0,q0)),(p,q0,q1)
 prefixcount+=1
 for bit,ch in enumerate(n):
  if not e.s.leaf(ch):continue
  leafcount+=1
  if q1==122 and bit==0:
   assert ch==('CD',5) and T[q1,bit]==(0,1,45);normalized_sites.append(p+'0')
  else:
   w,d,z=P[q0,bit];assert T[q1,bit]==(w,d,{535:529,139:122}.get(z,z))
assert prefixcount==2560 and leafcount==2561 and len(normalized_sites)==3
runtimepath=Path(a['runtime']['receipt']);assert sha(runtimepath)==a['runtime']['sha256'];r=json.loads(runtimepath.read_text())
assert r['status']=='PASS'and not r['failures']and not r['native_box_mismatches']
assert r['source_sha256']==sha(src)and r['table_sha256']==sha(native)
assert r['cases_checked']==r['expected_cases']==sum(2 if op=='CD'else 1 for _,op,_ in rows)==3358
assert r['frame_gap_constant']==64 and r['checker_sha256']==sha(L/'pra-machine/check_pra_runtime64.py')
assert r['runtime_sha256']==sha(L/'formula-encoding/pa196-backend/runtime_footprint.py')
readrows={tuple(x)for x in r['coverage']['read_rows']};assert readrows<=set(T)
assert {tuple(x)for x in r['coverage']['unread_rows']}==set(T)-readrows
box=json.loads((L/'formula-encoding/pa196-backend/native-box-protected-rows.json').read_text())
for x in box['rows']:assert T[x['q'],x['read']]==(x['write'],x['direction'],x['target'])
startupfile=Path(a['startup']['receipt']);assert sha(startupfile)==a['startup']['sha256'];boot=json.loads(startupfile.read_text())
assert boot['source_sha256']==sha(src)and boot['table_sha256']==sha(native)
assert boot['status']=='PASS_FRESH_BINARY_BLANK_STARTUP'and boot['steps']==128654 and boot['native_start']==74 and boot['native_root']==84 and boot['head']==-2
assert boot['no_prior_AX_execution'] and all(0<=i<len(rows) and not 50<i<2444 for i in boot['source_sites_before_and_at_entry'])
# The initial search may visit its MP routine at2444 onward before the first AX call; only51..2443 would contradict the first-AX statement.
f=boot['final_frame'];p=rows[50][0];assert f['site']==50 and f['path']==p==a['startup']['path'] and f['op']==rows[50][1:]
assert f['left']==[-1]and f['gap_marker']==77 and f['logical_registers']==[4,0,0,0,0,0,0,0,0]
values=f['physical_file'];assert len(values)==66 and values[:9]==[0,0,0,0,0,0,4,0,0]and all(v==1 for v in values[9:])
assert f['logical_registers']==[values[i]for i in[6,2,0,4,3,7,8,5,1]]
right=[int(b)for b in p]+[0]*(77-len(p))+[1]
for value in values:right+=[0]+[1]*(value+1)
expected=sorted({-1}|{i for i,b in enumerate(right)if b});assert expected==f['relative_ones']
bits=''.join(str(int(i in expected))for i in range(77));assert[i for i,(p,_,_)in enumerate(rows)if bits.startswith(p)]==[50]
assert {tuple(k)for k in boot['used_rows']}<=set(T)
covered=readrows|{tuple(x)for x in boot['used_rows']}|{(x['q'],x['read'])for x in box['rows']}
assert covered<=set(T) and {q for q,b in covered}==set(labels)
assert set(T)-covered=={(137,1)}
contract=a['source_contract'];assert contract['native_goal']==1 and contract['seed']==3 and contract['N1_unconditional'] and contract['retained_command_identities']==19
assert contract['POP_shifts']==9 and contract['PUSH_shifts']==7 and contract['DISCARD_shifts']==8
assert 'No new kernel theorem' in a['scope'] and 'unprovability/independence' in a['scope']
result={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_INDEPENDENT_Q195_PACKAGE_REVIEW','artifact_sha256':sha(pkg/'artifact.json'),'source_sha256':sha(src),'native_sha256':sha(native),'dense_sha256':sha(dense),'states_reachable':195,'rows':390,'all_reference_hashes_match':True,'patch_chain_exact':True,'decoder_prefixes_independently_checked':prefixcount,'leaf_entries_independently_checked':leafcount,'normalized_CD5_sites':normalized_sites,'runtime_cases_recomputed':3358,'retained_runtime_and_checker_hashes_match':True,'native_box_rows_checked':len(box['rows']),'fresh_startup_steps_from_receipt':boot['steps'],'fresh_startup_checker_source_reviewed':True,'candidate_startup_frame_independently_reconstructed':True,'startup_path':p,'startup_physical_fields':len(values),'covered_runtime_startup_box_rows':len(covered),'unused_rows':sorted(set(T)-covered),'all_working_states_observed':True,'full_runtime_or_startup_replayed':False,'scope':'Conventional ground-N consistency research candidate. No kernel, literal PA, or arithmetic independence claim.'}
(H/'q195-package-independent-review.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))


