from pathlib import Path
import json,hashlib,itertools,datetime
HERE=Path(__file__).resolve().parent;L=HERE.parents[1]
P=L/'q-machine/binary-formula-n-allocation'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
table=P/'candidate.native.tm';T={}
for line in table.read_text().splitlines():
 if line.startswith('#'):continue
 q,b,w,d,z=line.split();T[int(q),int(b)]=int(w),d,int(z)
r=json.loads((P/'runtime64.json').read_text());b=json.loads((P/'startup.json').read_text())
assert r['status']=='PASS' and b['status']=='PASS_FRESH_BINARY_BLANK_STARTUP'
assert r['table_sha256']==b['table_sha256']==sha(table)
box=json.loads((L/'formula-encoding/pa196-backend/native-box-protected-rows.json').read_text())
used=set(map(tuple,r['coverage']['read_rows']))|set(map(tuple,b['used_rows']))|{(x['q'],x['read'])for x in box['rows']}
compatible=[]
for q,z in itertools.combinations(sorted({q for q,bit in T}),2):
 if q in(74,84)or z in(74,84):continue
 rep=lambda v:z if v==q else v
 if all((q,bit)not in used or(z,bit)not in used or(T[q,bit][:2],rep(T[q,bit][2]))==(T[z,bit][:2],rep(T[z,bit][2]))for bit in(0,1)):compatible.append([q,z])
part={q:0 for q,bit in T};part[254]=1
while True:
 groups={};new={}
 for q in sorted(part):
  sig=None if q==254 else tuple((w,d,part[z])for w,d,z in(T[q,0],T[q,1]))
  new[q]=groups.setdefault(sig,len(groups))
 if len(set(new.values()))==len(set(part.values())):break
 part=new
out={}
for q,c in new.items():out.setdefault(c,[]).append(q)
relax=[]
for k in(2,4,8):
 f=HERE/f'relax{k}/allocation.json';a=json.loads(f.read_text())
 assert a['source_sha256']==r['source_sha256']
 relax.append({'maximum_subtree_leaves':k,'receipt_sha256':sha(f),'status':a['status'],'states':a['states'],'relaxed_nodes':a['relaxed_nodes'],'new_nodes':a['new_nodes'],'fixed_nodes':a['fixed_nodes']})
report={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'BOUNDED_PHYSICAL_NEIGHBORHOOD_NO_GAIN','table_sha256':sha(table),'source_sha256':r['source_sha256'],'runtime_sha256':sha(P/'runtime64.json'),'startup_sha256':sha(P/'startup.json'),'combined_required_rows':len(used),'table_rows':len(T),'unread_rows':sorted(set(T)-used),'single_observation_preserving_quotient_pairs':compatible,'nontrivial_exact_bisimulation_classes':[x for x in out.values()if len(x)>1],'retained_role_relaxations':relax,'scope':'Excludes only exact bisimulation, one-pair row-preserving quotient, and three inherited-constraint allocator choices. No impossibility claim about context-sensitive folds or other encodings. No runtime or startup replay.'}
(HERE/'binary197-physical-screen.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
