"""Package the measured full-Q CADJ218 candidate; no proof-status promotion."""
from pathlib import Path
import json,hashlib,datetime
H=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
A=H/'allocation-q219-bundle-first-TEM';P=H/'q-full218';P.mkdir(exist_ok=True)
source=H/'q219-bundle-TEM.sites.json';native=A/'candidate.native.tm'
assert sha(source)=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
assert sha(native)=='c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f'
T={}
for line in native.read_text().splitlines():
 if line.startswith('#'):continue
 q,b,v,d,r=line.split();T[int(q),int(b)]=int(v),d,int(r)
states=sorted({q for q,b in T});assert len(states)==218 and len(T)==436 and 254 not in states
order=[74]+[q for q in states if q!=74];mp={q:i for i,q in enumerate(order)};mp[254]=218
reach={74};todo=[74]
while todo:
 q=todo.pop()
 for b in (0,1):
  r=T[q,b][2]
  if r!=254 and r not in reach:reach.add(r);todo.append(r)
assert reach==set(states)
dense=''.join(f'{mp[q]} {b} {v} {d} {mp[r]}\n'for q in order for b in(0,1)for v,d,r in[T[q,b]])
(P/'machine.native.tm').write_bytes(native.read_bytes());(P/'machine.tm').write_text(dense,newline='\n');(P/'source.sites.json').write_bytes(source.read_bytes());(P/'startup.json').write_bytes((A/'startup.json').read_bytes())
cal=(H/'q-full222/calibration.txt').read_text().replace('Q222','Q218').replace('The theory axiom is complemented adjunction:', 'The theory axiom remains complemented adjunction:').replace('Its bound labels are the distinct computed fresh labels R(x,y), E(x,y).', 'Its existential witness label is E(x,y), and its inner universal label is R(x,y). Both are fresh: for p=Cantor(x,y), p>=x,y, so 4p+1 and4p+3 exceed both inputs; their residues differ modulo4. Swapping these two labels in the entire theory formula is therefore alpha-renaming. The truth/false encodings and every logical head are unchanged.').replace('202 DAG nodes, 4710','199 DAG nodes, 4702').replace('source-price script','fresh-binder source-price script').replace('The old price receipt says conditional because it predates the subsequently reviewed comparison; the new comparison and its source SHA are now pinned here.','The original CADJ price and interpretation refer to the earlier fresh-label ordering. The binder-pair receipt pins this exact alpha-renamed formula and verifies all outside instructions/control edges.').replace('222 reachable working states, 444 rows; all6117','218 reachable working states, 436 rows; all6109').replace('halt222','halt218').replace('remains27','remains23')
cal += '\nCompared with Q221, the two conjuncts encoding the CADJ biconditional are exchanged, followed by binary source regrouping. Put X=R(z,u), Y=R(x,u), Z=E(u,y). The matrix is And((Y implies Z) implies X, X implies (Y implies Z)); this is propositionally equivalent to the old order. The finite Boolean check and exact emitted formula are pinned. A fixed conjunction-commutation proof in the retained classical calculus transports the comparison; no new set or arithmetic axiom is used.\n'
cal += '\nCompared with Q219, the guarded conjunction order changes from EqVac, MemVac, CADJ to CADJ, EqVac, MemVac. In both cases the emitted expression is not(A implies(B implies not C)); it is exactly the conjunction of all three formulas. All six inherited heads, the added SYM head, the outer guard, and the bundle position are unchanged. The finite permutation check and independent source delta audit are pinned. That audit gives direct fixed implication-only proofs in both directions, treating the false alias as an arbitrary atom, so this permutation requires no completeness theorem. It checks all2603 outside-final-bundle instruction/control-edge pairs unchanged and confirms both stack positions.\n'
(P/'calibration.txt').write_text(cal,encoding='utf-8')
old=json.loads((H/'q-full222/artifact.json').read_text());paths=[]
for f in old['files']:
 p=Path(f['path'])
 if p.parent==H/'allocation-cadj' or p.name in ['calibration.txt','check_cadj_startup.py']:continue
 paths.append(p)
paths += [A/x for x in ['allocation.json','prefix-map.json','runtime.json','startup.json']]
paths += [H/'price_cadj_binders.py',H/'cadj-binder-pairs-price.json',H/'check_q218_startup.py',H/'price_q219_bundle_order.py',H/'q219-bundle-order-price.json',H/'q218-bundle-permutation.json',H/'price_cadj_final_matrices.py',H/'cadj-ER-final-matrix-price.json',H/'cadj-conjunct-commutation.json',H/'price_q221_width.py',H/'q221-width-price.json',P/'calibration.txt',Path(__file__).resolve()]
paths += [H.parents[1]/'k-schema/viable-alternative'/name for name in ['q219-logical-delta-review.txt','q219-logical-delta-audit.json','q218-logical-delta-review.txt','q218-logical-delta-audit.json','audit_q218_logical_delta.py']]
assert sha(H.parents[1]/'k-schema/viable-alternative/q218-logical-delta-review.txt')=='ad827c02915b15335c710660fe3461bd31dae6876354b43bb888275f8239452a'
assert sha(H.parents[1]/'k-schema/viable-alternative/q218-logical-delta-audit.json')=='a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29'
assert sha(H.parents[1]/'k-schema/viable-alternative/audit_q218_logical_delta.py')=='07f98fa1278ad36f4e677759f5ade3ba4d801a1e322850fe89bfe1f606083624'
runtime=json.loads((A/'runtime.json').read_text());startup=json.loads((A/'startup.json').read_text());alloc=json.loads((A/'allocation.json').read_text())
assert runtime['status']=='PASS'and runtime['cases_checked']==runtime['expected_cases']==6109
assert startup['status']=='PASS_FRESH_FULL_Q_STARTUP'and startup['steps']==128704
for r in [runtime,startup]:assert r['source_sha256']==sha(source)and r['table_sha256']==sha(native)
r={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'RESEARCH_FULL_FOL_Q_SOURCE_RUNTIME_STARTUP_PASS','states':218,'rows':436,'reachable_states':218,'source_sha256':sha(source),'native_sha256':sha(native),'dense_sha256':sha(P/'machine.tm'),'native_start':74,'native_halt':254,'dense_start':0,'dense_halt':218,'source_metrics':alloc['metrics'],'runtime_cases':6109,'startup_steps':128704,'stack_heads':9,'kernel_theorem':False,'PA_internal':False,'weak_base_independence':False,'files':[{'path':str(p),'bytes':p.stat().st_size,'sha256':sha(p)}for p in paths]}
(P/'artifact.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'package':str(P),'artifact_sha256':sha(P/'artifact.json'),'dense_sha256':r['dense_sha256']}))
