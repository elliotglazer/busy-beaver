"""Source-only enclosing input-P intake. No native generation or replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,hashlib,json,time
START=time.monotonic();W=Path(__file__).resolve().parents[3];HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
BASE=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py'
assert sha(BASE)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
s=BASE.read_text();cut='r=source_check(c);source_negatives=[]';assert s.count(cut)==1
g={'__file__':str(BASE)};exec(compile(s.split(cut)[0],str(BASE),'exec'),g)
ts=g['ts'];mk=g['mk'];num=g['num'];I=g['imp'];Q=g['quant'];F=g['F'];pair=g['pair'];both=g['both'];free=g['free'];sub=g['replace_free'];parts=g['p_parts'];N=lambda x:I(x,F)
P=g['new_f'][3];T=g['old_f'][3]
assert P==g['at']('canonical',8084) and T==g['at']('fields',1842)
assert parts(P)==g['cp'] and parts(T)==g['mp']
capture_start=len(g['source_captures'])
v,b=pair(P,'Q');assert v==num(31)
Pfirst=Q(26,sub(b,31,26));v,b=pair(Pfirst,'Q');assert v==num(26)
first_domain,InnerOld=pair(b);v,b=pair(InnerOld,'Q');assert v==num(32)
InnerNew=Q(27,sub(b,32,27));Aligned=Q(26,I(first_domain,InnerNew))
assert parts(Aligned)[:2]==parts(T)[:2]==(26,27)
_,_,DR0,DS0,W0,S0,C0=parts(Aligned)
_,_,DR1,DS1,W1,S1,C1=parts(T)
assert C0==g['common'] and C1==g['mp'][-1]
assert sub(C0,32,27)==C0
R=lambda a,b:mk('R',num(a),num(b));D=lambda r,p:Q(p,I(R(1,p),R(r,p)))
assert (DR0,DS0,DR1,DS1)==(D(26,32),D(27,33),D(26,27),D(27,28))
assert free(P)==free(T)==free(Aligned)=={1,29}
assert free(W0)==free(W1)=={1,26,27}
assert free(S0)==free(S1)=={1,26,29}
assert free(C0)==free(C1)=={1,26}
# Same independent complete App/Well parser used in the clause reviews.
PARSER=W/'lanes/integration/q-gamma0-independent-source-review/review_source.py'
assert sha(PARSER)=='8bfb95310148c5bb82571c22681b2fcb1f99619e8bbb79f6ce0263ec5fcd0cf0'
classes=[z for z in ast.parse(PARSER.read_text(encoding='utf-8-sig')).body if isinstance(z,ast.ClassDef)and z.name=='Read'];assert len(classes)==1
exec(compile(ast.Module(body=classes,type_ignores=[]),str(PARSER),'exec'));rd=Read()
rd.well(W0,26,27);rd.well(W1,26,27)
subset_members=[]
for side,j in [('retained_canonical',S0),('intermediate',S1)]:
 x,b=rd.alld(j);y,b=rd.alld(b);a,b=pair(b)
 rd.app(a,26,x,y);rd.app(b,29,x,y)
 subset_members.append({'side':side,'members':[x,y],'direction':'tested relation26 subset of ambient relation29'})
DEFS={'CanonicalInputP8084':P,'IntermediateInputP1842':T,'FirstOuterAlignedP':Pfirst,'BothOuterAlignedP':Aligned,'SecondOuterBefore':InnerOld,'SecondOuterAfter':InnerNew,'RetainedCanonicalDomain26':DR0,'RetainedCanonicalDomain27':DS0,'IntermediateDomain26':DR1,'IntermediateDomain27':DS1,'RetainedCanonicalWell':W0,'IntermediateWell307':W1,'RetainedCanonicalSubset':S0,'IntermediateSubset408':S1,'CanonicalCommonP0':C0,'IntermediateP0_1836':C1,'RetainedGuardMatrix':I(W0,I(S0,C0)),'IntermediateGuardMatrix':I(W1,I(S1,C1))}
LEAVES={'outer_first':I(P,Pfirst),'outer_second_inner':I(InnerOld,InnerNew),'outer_second_full':I(Pfirst,Aligned),'outer_both':I(P,Aligned),'well_contravariant':I(W1,W0),'subset_contravariant':I(S1,S0),'domain26_contravariant':I(DR1,DR0),'domain27_contravariant':I(DS1,DS0),'p0_covariant':I(C0,C1),'guarded_matrix':I(DEFS['RetainedGuardMatrix'],DEFS['IntermediateGuardMatrix']),'final_input_p':I(P,T)}
DEFS.update({k+'_required':v for k,v in LEAVES.items()})
# Compare exact existing closed exports, not producer labels or alpha equivalence.
def reader(c):
 @lru_cache(None)
 def go(j):
  t=c['terms'][j]
  if t[0]in('NUM','VAR'):return mk(*t)
  assert t[0]in('I','Q','R','E')and all(type(k)is int and 0<=k<j for k in t[1:])
  return mk(t[0],go(t[1]),go(t[2]))
 return go
roots=[W/'lanes/equality-seed/full-q-n-calculus',W/'lanes/k-schema/viable-alternative',W/'lanes/logical-basis/bb195-metatheory']
files=[]
for root in roots:
 files.extend(p for p in root.glob('native-*-certificate.json')if any(k in p.name for k in['well','subset','whole-p','p-outer']))
# Include recent concrete Well certificates from completed clause families.
for root in (W/'lanes/integration').glob('q-gamma*-complete'):
 files.extend(root.glob('native-*-well-certificate.json'));files.extend(root.glob('native-*-*_well-certificate.json'))
files=sorted(set(files));inventory=[];matches=[];near=[];skipped=[]
for p in files:
 assert time.monotonic()-START<20
 size=p.stat().st_size
 if size>=3*1048576:skipped.append({'path':str(p.relative_to(W)),'reason':'over input byte cap'});continue
 raw=p.read_bytes();c=json.loads(raw)
 if len(c.get('terms',[]))>=50000:skipped.append({'path':str(p.relative_to(W)),'reason':'over input term cap'});continue
 if not c.get('terms'):continue
 at=reader(c);exports=[]
 if 'templates'in c:
  exports=[(t['name'],t['output'])for t in c['templates']if not t.get('parameters')and not t.get('guards')and t.get('proof')]
 elif c.get('proof')and 'output'in c:exports=[(c.get('export','linked endpoint'),c['output'])]
 item={'path':str(p.relative_to(W)).replace('\\','/'),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(c['terms']),'closed_exports_checked':len(exports)};inventory.append(item)
 for name,j in exports:
  node=at(j)
  for leaf,want in LEAVES.items():
   if node==want:matches.append({'leaf':leaf,'export':name,**item})
  if free(node)in({1,26,27},{1,26,29}):
   for leaf in ['well_contravariant','subset_contravariant']:
    want=LEAVES[leaf]
    if node!=want and free(node)==free(want)and g['alpha_normal'](node)==g['alpha_normal'](want):near.append({'leaf':leaf,'export':name,'path':item['path'],'sha256':item['sha256'],'status':'alpha-equivalent endpoints only; NOT a reusable exact theorem'})
# Concrete domain CALL signatures are genuinely exact, including each guard.
dp=W/'lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json'
assert sha(dp)=='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'
dc=json.loads(dp.read_bytes());assert len(dc['terms'])<50000 and dp.stat().st_size<3*1048576
byname={t['name']:t for t in dc['templates']};domain_calls=[]
for row,old,new in[(26,27,32),(27,28,33)]:
 for name,probe,a,b in [('domainFreshToProbe2',old,D(row,old),D(row,2)),('domainProbe2ToFresh',new,D(row,2),D(row,new))]:
  s=byname[name];assert len(s['parameters'])==2 and not s['guards'];mapping=dict(zip(s['parameters'],[num(row),num(probe)]))
  @lru_cache(None)
  def inst(j):
   if j in mapping:return mapping[j]
   t=dc['terms'][j]
   if t[0]=='NUM':return num(t[1])
   assert t[0]in('I','Q','R','E');return mk(t[0],inst(t[1]),inst(t[2]))
  guards=[]
  for x,y in s['disequalities']:
   x,y=ts[inst(x)],ts[inst(y)];assert x[0]==y[0]=='NUM'and x[1]!=y[1];guards.append([x[1],y[1]])
  assert inst(s['output'])==I(a,b)
  key=f'{name}_{row}_{probe}';DEFS[key]=I(a,b)
  domain_calls.append({'definition':key,'export':name,'actual_arguments':[row,probe],'true_disequalities':guards,'path':str(dp.relative_to(W)).replace('\\','/'),'sha256':sha(dp),'status':'exact schema instance; replay and composition required in future production'})
# Serialize only needed complete endpoint DAGs, not imported proof tables.
terms=[];pool={}
@lru_cache(None)
def put(j):
 t=ts[j];u=t if t[0]in('NUM','VAR')else(t[0],put(t[1]),put(t[2]))
 assert u[0]!='VAR'
 if u not in pool:pool[u]=len(terms);terms.append(list(u))
 return pool[u]
definitions={k:put(v)for k,v in DEFS.items()}
clausepairs=[]
for i,(a,b)in enumerate(zip(g['conjuncts'](C0),g['conjuncts'](C1))):
 clausepairs.append({'index':i,'source':put(a),'target':put(b),'required_arrow':put(I(a,b))})
assert len(clausepairs)==11 and len(terms)<50000
for leaf in ['well_contravariant','subset_contravariant']:
 assert g['alpha_normal'](pair(LEAVES[leaf])[0])==g['alpha_normal'](pair(LEAVES[leaf])[1])
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_ONLY_ENCLOSING_INPUT_P_INTAKE','reviewer_sha256':sha(Path(__file__)),'independent_source_reader_sha256':sha(BASE),'source_inputs':g['inputs'],'source_positions':{'canonical_root':9457,'canonical_u':9325,'canonical_input_p':8084,'intermediate_input_p':1842,'canonical_fields':[1006,1011,4246,7117,8078],'intermediate_fields':[17,22,307,408,1836]},'source_path_to_canonical_u':g['intake']['source_path']['to_literal_U9325_ast_child_path'],'direction':'Canonical inputP8084 -> intermediate inputP1842','free_labels':[1,29],'outer_changes':[[31,26],[32,27]],'outer_source_capture_events':g['source_captures'][capture_start:],'support_change_vacuous_only_on_p0':True,'well_polarity':'IntermediateWell307 -> RetainedCanonicalWell, contravariant','subset_polarity':'IntermediateSubset408 -> RetainedCanonicalSubset, contravariant','subset_semantics':subset_members,'p0_polarity':'CanonicalCommonP0 -> IntermediateP0_1836, covariant','domain_compositions':[[26,27,2,32],[27,28,2,33]],'exact_closed_export_matches':matches,'near_matches_not_proofs':near,'scanned_existing_artifacts':inventory,'skipped_candidates':skipped,'exact_domain_schema_instances':domain_calls,'definitions':definitions,'eleven_clause_interfaces':clausepairs,'terms':terms,'required_leaf_priority':['two contravariant Well/Subset proofs unless exact export matches exist','paid first and second outer binder conversion','eleven independently accepted clause suppliers plus ten paid conjunction maps','domain-instance replays and guarded/quantified composition after the eleven suppliers are accepted'],'scope':'Source definitions and exact saved-export inventory only. No native replay, new proof, complete P0/P/U/X0 or kernel claim. Exact exported matches require confirmation of prior acceptance and actual replay before consumption. Alpha equivalence is not a proof. Do not produce whole P until all eleven clause suppliers are independently accepted.','seconds':time.monotonic()-START}
assert report['seconds']<25
out=HERE/'enclosing-input-p-intake.json';assert not out.exists()
raw=(json.dumps(report,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
out.write_bytes(raw)
print(json.dumps({'status':report['status'],'seconds':report['seconds'],'bytes':len(raw),'terms':len(terms),'scanned_artifacts':len(inventory),'exact_matches':matches,'near_match_count':len(near),'skipped':skipped,'outer_captures':report['outer_source_capture_events'],'subset_members':subset_members,'domain_calls':domain_calls},indent=2))
