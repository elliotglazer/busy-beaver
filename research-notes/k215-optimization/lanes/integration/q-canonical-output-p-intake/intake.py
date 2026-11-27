"""Source-only output-P interface intake; no proof generation or replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,hashlib,json,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
BASE=W/'lanes/integration/q-input-p-well-independent-review/review.py'
assert sha(BASE)=='7d5064bd947117e3d4017ead0b63ced432cd91a1b9220bb94111c5837c1f733b'
# Execute only this inspected independent review's source intake, stopping before
# its grammar, certificate check, native replay, controls and output driver.
m=ast.parse(BASE.read_text(encoding='utf-8-sig'));body=[]
for st in m.body:
 if isinstance(st,ast.Try):
  for z in st.body:
   if isinstance(z,ast.ClassDef):break
   body.append(z)
  break
 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='OUT'for t in st.targets):continue
 if isinstance(st,ast.Assert):continue
 body.append(st)
g={'__file__':str(BASE)};exec(compile(ast.Module(body=body,type_ignores=[]),str(BASE),'exec'),g)
ts=g['ts'];mk=g['mk'];num=g['num'];I=g['I'];Q=g['Q'];R=g['R'];F=g['F'];pair=g['pair'];both=g['both'];free=g['free'];sub=g['subst'];qr=g['qread'];reader=g['reader'];pf=g['pfields'];N=lambda x:I(x,F)
BOTH=lambda a,b:N(I(a,N(b)))
cx,cf=g['cx'],g['cf'];C=g['raw_canonical_fields'][7];A=g['raw_intermediate_fields'][7]
assert C==cx(9292)and A==cf(2923)
cop,iop=pf(C),pf(A);assert cop[:2]==(33,34)and iop[:2]==(28,29)
assert free(C)==free(A)=={1,31};assert cop[-1]==cx(9286)and iop[-1]==cf(2917)
# Derive polarity from the actual syntax and correlate with all four saved
# domain-arrow endpoints. Typed universals reverse their guards; existentials
# and conjunctions preserve output-P's positive occurrence.
def path_to(node,target):
 todo=[(node,[])];seen=set()
 while todo:
  j,p=todo.pop()
  if j==target:return p
  if j in seen:continue
  seen.add(j);t=ts[j]
  if t[0]in('I','Q'):
   for side in(2,1):todo.append((t[side],p+[side]))
 raise AssertionError('field absent from parent')
def polarity(node,path):
 sign=1
 for side in path:
  t=ts[node];assert t[0]in('I','Q')
  if t[0]=='I'and side==1:sign=-sign
  node=t[side]
 return sign
CU=cx(9325);IU=g['source_u'];paths={}
for name,u,pin,pout in [('canonical',CU,cx(8084),C),('intermediate',IU,cf(1842),A)]:
 pi,po=path_to(u,pin),path_to(u,pout);assert polarity(u,pi)==-1 and polarity(u,po)==1
 paths[name]={'input_P':pi,'output_P':po,'input_polarity':-1,'output_polarity':1}
four=g['docs']['fields'];dfour=reader(four);domain_correspondence=[]
for index,pr in zip([0,1,4,5],four['proofs']):
 c,i=g['raw_canonical_fields'][index],g['raw_intermediate_fields'][index]
 want=I(c,i)if index in(0,1)else I(i,c)
 assert dfour(pr['output'])==want==dfour(pr['proof'][pr['endpoint']]['formula'])
 domain_correspondence.append({'field_index':index,'name':pr['name'],'direction':'canonical to intermediate'if index in(0,1)else'intermediate to canonical','saved_output':pr['output']})
# Align target P's actual binders. This constructs formulas only, not a proof.
v,b=qr(C);First=Q(28,sub(b,33,28));v,b=qr(First);dc,inner=pair(b);w,b=qr(inner);assert w==34
inner_aligned=Q(29,sub(b,34,29));Aligned=Q(28,I(dc,inner_aligned));cap=pf(Aligned)
assert cap[:2]==iop[:2]and free(Aligned)=={1,31}and not g['captures']
CDR,CDS,CW,CS,CP0=cap[2:];IDR,IDS,IW,IS,IP0=iop[2:]
assert CP0==sub(cx(9286),33,28)and sub(CP0,34,29)==CP0
assert free(CP0)==free(IP0)=={1,28};assert free(CW)==free(IW)=={1,28,29};assert free(CS)==free(IS)=={1,28,31}
DOM=lambda r,p:Q(p,I(R(1,p),R(r,p)))
assert (CDR,CDS,IDR,IDS)==tuple(DOM(r,p)for r,p in[(28,34),(29,35),(28,29),(29,30)])
# Reuse only the independently inspected grammar class, not its source or proof driver.
GRAM=W/'lanes/integration/q-gamma0-independent-source-review/review_source.py'
assert sha(GRAM)=='8bfb95310148c5bb82571c22681b2fcb1f99619e8bbb79f6ce0263ec5fcd0cf0'
classes=[z for z in ast.parse(GRAM.read_text(encoding='utf-8-sig')).body if isinstance(z,ast.ClassDef)and z.name=='Read'];assert len(classes)==1
exec(compile(ast.Module(body=classes,type_ignores=[]),str(GRAM),'exec'))
class TraceRead(Read):
 def __init__(self):self.domains=[];self.apps=[];self.wells=[];self.nbs=[]
 def dom(self,j,r):
  p,_=self.q(j);super().dom(j,r);self.domains.append([r,p])
 def app(self,j,r,x,y):super().app(j,r,x,y);self.apps.append([r,x,y])
 def well(self,j,r,s):super().well(j,r,s);self.wells.append([r,s])
 def nb(self,j,x,y):super().nb(j,x,y);self.nbs.append([x,y])
sem=W/'lanes/equality-seed/full-q/concrete-interpretation';semantic_pins={}
for f,pin in g['docs']['canonical']['sources'].items():assert sha(sem/f)==pin;semantic_pins[f]=pin
rd=TraceRead();rd.well(CW,28,29);rd.well(IW,28,29);subsets=[]
for name,j in [('canonical_aligned',CS),('intermediate',IS)]:
 rr=TraceRead();x,b=rr.alld(j);y,b=rr.alld(b);a,b=pair(b);rr.app(a,28,x,y);rr.app(b,31,x,y)
 subsets.append({'side':name,'members':[x,y],'apps':rr.apps,'domains':rr.domains})
def clauses(j):
 out=[]
 for k in range(10):a,j=both(j);out.append(a)
 return out+[j]
cclauses,iclauses=clauses(CP0),clauses(IP0)
original_ids=[8354,8386,8644,8684,8711,8745,8811,8877,9094,9200,9256]
intermediate_ids=[1957,1989,2249,2289,2327,2376,2442,2508,2725,2831,2887]
assert cclauses==[sub(cx(j),33,28)for j in original_ids]
assert iclauses==[cf(j)for j in intermediate_ids]
def parse_clause(j,index,source_row):
 rr=TraceRead();relations=[];objects=[]
 nrel=2 if index in(2,3,8,9,10)else 1 if index in(0,1,6,7)else 0
 for _ in range(nrel):
  r,j=rr.alld(j);s,j=rr.alld(j);well,j=pair(j);rr.well(well,r,s);relations.append([r,s])
 if index==5:
  for _ in range(2):v,j=rr.alld(j);objects.append(v)
 out,j=rr.exd(j);support,j=rr.exd(j);well,j=both(j);rr.well(well,out,support)
 x,j=rr.alld(j);y,j=rr.alld(j);outapp,condition=rr.iff(j);sourceapp,gamma=both(condition)
 rr.app(outapp,out,x,y);rr.app(sourceapp,source_row,x,y)
 r=relations[0][0]if relations else None;s=relations[1][0]if len(relations)>1 else None
 if index==0:rr.app(gamma,r,x,y)
 elif index==1:rr.app(rr.neg(gamma),r,x,y)
 elif index==2:a,b=pair(gamma);rr.app(rr.neg(a),r,x,y);rr.app(b,s,x,y)
 elif index==3:a,b=both(gamma);rr.app(a,r,x,y);rr.app(b,s,x,y)
 elif index==4:rr.nb(gamma,x,y)
 elif index==5:a,b=both(rr.neg(gamma));rr.nb(a,x,objects[0]);rr.nb(b,y,objects[1])
 elif index==6:rr.app(gamma,r,x,x)
 elif index==7:rr.app(gamma,r,y,y)
 else:
  diagonal,exists=both(gamma);rr.nb(diagonal,x,y);z,body=rr.exd(exists);a,b=both(body)
  rr.app(a,r,z,z)if index in(8,9)else rr.app(a,r,x,z)
  rr.app(b,s,z,y)if index==8 else rr.app(b,s,x,z)
 return {'relation_parameters':relations,'object_parameters':objects,'output_witnesses':[out,support],'members':[x,y],'typed_domains':rr.domains,'full_apps':rr.apps,'full_wells':rr.wells,'full_Nb_occurrences':len(rr.nbs)}
parsed=[]
for n,(a,c)in enumerate(zip(iclauses,cclauses)):
 assert free(a)==free(c)=={1,28}
 parsed.append({'index':n,'original_canonical_node':original_ids[n],'intermediate_node':intermediate_ids[n],'intermediate':parse_clause(a,n,28),'canonical_aligned':parse_clause(c,n,28)})
# Alpha normalization returns a compact internal DAG key. Free relation rel is
# deliberately mapped to a role only for documenting shape correspondence.
npool={}
def nm(*t):
 if t not in npool:npool[t]=len(npool)
 return npool[t]
@lru_cache(None)
def norm(j,ctx=(),rel=None):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return nm('F')
 if t[0]in('R','E'):
  def arg(k):
   v=ts[k][1]
   return ('bound',ctx.index(v))if v in ctx else('relation',)if v==rel else('free',v)
  return nm(t[0],arg(t[1]),arg(t[2]))
 if t[0]=='I':return nm('I',norm(t[1],ctx,rel),norm(t[2],ctx,rel))
 v,b=qr(j);return nm('Q',norm(b,(v,)+ctx,rel))
assert norm(A)==norm(C)==norm(Aligned)
assert all(norm(a)==norm(c)for a,c in zip(iclauses,cclauses))
DEFS={'IntermediateU':IU,'CanonicalU9325':CU,'IntermediateOutputP2923':A,'CanonicalOutputP9292':C,'CanonicalOutputPFirstAligned':First,'CanonicalOutputPBothAligned':Aligned,'CanonicalSecondBinderBefore':inner,'CanonicalSecondBinderAfter':inner_aligned,'IntermediateWell':IW,'RetainedCanonicalWell':CW,'IntermediateSubset':IS,'RetainedCanonicalSubset':CS,'IntermediateP0_2917':IP0,'RetainedCanonicalP0':CP0,'OriginalCanonicalP0_9286':cop[-1],'IntermediateRowDomain':IDR,'IntermediateSupportDomain':IDS,'RetainedCanonicalRowDomain':CDR,'RetainedCanonicalSupportDomain':CDS}
LEAVES={'output_P':I(A,C),'output_P_to_aligned_target':I(A,Aligned),'target_outer_both_reverse':I(Aligned,C),'target_outer_first_reverse':I(First,C),'target_outer_second_reverse':I(Aligned,First),'target_inner_second_reverse':I(inner_aligned,inner),'well_contravariant':I(CW,IW),'subset_contravariant':I(CS,IS),'row_domain_contravariant':I(CDR,IDR),'support_domain_contravariant':I(CDS,IDS),'P0_covariant':I(IP0,CP0)}
for n,(a,c)in enumerate(zip(iclauses,cclauses)):LEAVES['gamma'+str(n)]=I(a,c)
DEFS.update({k+'_required':v for k,v in LEAVES.items()})
# Verify exact endpoints in existing accepted input-P clauses. No claim of
# transporting a theorem by alpha equality or by renaming literal labels.
acceptance_files=sorted((W/'review').glob('q-canonical-input-p-gamma*-complete-accepted-*.json'))
accepted=[];accepted_paths={};input_common=sub(cx(8078),31,26);input_source_clauses=clauses(input_common);input_target_clauses=clauses(cf(1836))
for ap in acceptance_files:
 ar=json.loads(ap.read_bytes());n=ar['source_positions']['clause_index'];cp=W/ar['certificate'];pin=ar['certificate_sha256'];assert sha(cp)==pin
 cc=json.loads(cp.read_bytes());assert cp.stat().st_size<3*1048576 and len(cc['terms'])<50000
 at=reader(cc);endpoint=at(cc['output']);want=I(input_source_clauses[n],input_target_clauses[n]);assert endpoint==want
 entry={'index':n,'acceptance_path':str(ap.relative_to(W)).replace('\\','/'),'acceptance_sha256':sha(ap),'certificate':ar['certificate'],'certificate_sha256':pin,'exact_output_P_clause_match':endpoint==LEAVES['gamma'+str(n)],'shape_matches_reverse_after_free_relation_correspondence':norm(input_source_clauses[n],(),26)==norm(cclauses[n],(),28)and norm(input_target_clauses[n],(),26)==norm(iclauses[n],(),28)}
 accepted.append(entry);accepted_paths[cp.resolve()]=entry
# Gamma4 uses an older native certificate and historical checkpoint acceptance.
checkpoint=W/'review/checkpoint-20261119T024853Z-q-eleven-clauses-and-guards.json'
assert checkpoint.exists();checkpoint_text=checkpoint.read_text()
g4=W/'lanes/equality-seed/full-q-n-calculus/native-canonical-u-input-p-gamma4-certificate.json';g4pin='9f1e038471049611cdb77e489acbd4bc638c63f34c107581a6e821c5fd9ba09b';assert sha(g4)==g4pin
c4=json.loads(g4.read_bytes());assert g4.stat().st_size<3*1048576 and len(c4['terms'])<50000
r4=c4['templates'][-1];e4=reader(c4)(r4['output']);assert e4==I(input_source_clauses[4],input_target_clauses[4])
accepted.append({'index':4,'acceptance_path':str(checkpoint.relative_to(W)).replace('\\','/'),'acceptance_sha256':sha(checkpoint),'certificate':str(g4.relative_to(W)).replace('\\','/'),'certificate_sha256':g4pin,'exact_output_P_clause_match':e4==LEAVES['gamma4'],'shape_matches_reverse_after_free_relation_correspondence':norm(input_source_clauses[4],(),26)==norm(cclauses[4],(),28)and norm(input_target_clauses[4],(),26)==norm(iclauses[4],(),28)})
assert sorted(x['index']for x in accepted)==list(range(11))
# Inventory exact saved closed exports in relevant libraries and old output-P
# lanes. Unaccepted matches would still require an acceptance/replay check.
roots=[W/'lanes/equality-seed/full-q-n-calculus',W/'lanes/k-schema/viable-alternative',W/'lanes/logical-basis/bb195-metatheory',W/'lanes/q-machine/viable-alternative']
files=set(accepted_paths)|{g4.resolve()}
for root in roots:
 files.update(p.resolve()for p in root.glob('native-*-certificate.json')if any(s in p.name for s in['well','subset','output-pt','whole-p','p-outer']))
for root in (W/'lanes/integration').glob('q-input-p-*'):files.update(p.resolve()for p in root.glob('native-*-certificate.json'))
exact=[];reverse_matches=[];inventory=[];skipped=[]
for cp in sorted(files):
 assert time.monotonic()-START<21
 if cp.stat().st_size>=3*1048576:skipped.append({'path':str(cp.relative_to(W)),'reason':'byte cap'});continue
 cc=json.loads(cp.read_bytes())
 if len(cc.get('terms',[]))>=50000:skipped.append({'path':str(cp.relative_to(W)),'reason':'term cap'});continue
 at=reader(cc);exports=[]
 if 'templates'in cc:exports=[(s['name'],s['output'])for s in cc['templates']if not s['parameters']and not s['guards']]
 elif 'output'in cc and 'proof'in cc:exports=[(cc.get('export','linked endpoint'),cc['output'])]
 item={'path':str(cp.relative_to(W)).replace('\\','/'),'sha256':sha(cp),'bytes':cp.stat().st_size,'terms':len(cc.get('terms',[])),'closed_exports':len(exports)};inventory.append(item)
 for name,pos in exports:
  endpoint=at(pos)
  for leaf,want in LEAVES.items():
   if endpoint==want:exact.append({'leaf':leaf,'export':name,**item})
   a,b=pair(want)
   if endpoint==I(b,a):reverse_matches.append({'leaf':leaf,'export':name,**item})
# Verify generic domain schemas at exact literal arguments; this is source-only.
dp=W/'lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json';assert sha(dp)=='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'
dc=json.loads(dp.read_bytes());assert dp.stat().st_size<3*1048576 and len(dc['terms'])<50000
byname={s['name']:s for s in dc['templates']};domain_calls=[]
for row,start,end in[(28,34,29),(29,35,30)]:
 for name,probe,a,b in[('domainFreshToProbe2',start,DOM(row,start),DOM(row,2)),('domainProbe2ToFresh',end,DOM(row,2),DOM(row,end))]:
  s=byname[name];mapping=dict(zip(s['parameters'],[num(row),num(probe)]));assert len(mapping)==2 and not s['guards']
  @lru_cache(None)
  def inst(j):
   if j in mapping:return mapping[j]
   t=dc['terms'][j]
   if t[0]=='NUM':return num(t[1])
   assert t[0]in('I','Q','R','E');return mk(t[0],inst(t[1]),inst(t[2]))
  assert inst(s['output'])==I(a,b);guards=[]
  for x,y in s['disequalities']:
   x,y=ts[inst(x)],ts[inst(y)];assert x[0]==y[0]=='NUM'and x[1]!=y[1];guards.append([x[1],y[1]])
  domain_calls.append({'export':name,'actual_arguments':[row,probe],'literal_guards':guards,'certificate_sha256':sha(dp),'status':'exact formula instance only; replay and composition still required'})
# Export full source formulas as a compact DAG, not proof trees.
terms=[];stored={}
@lru_cache(None)
def put(j):
 t=ts[j];u=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]));assert u[0]!='VAR'
 if u not in stored:stored[u]=len(terms);terms.append(list(u))
 return stored[u]
definitions={k:put(v)for k,v in DEFS.items()}
for n,entry in enumerate(parsed):entry.update(intermediate=entry['intermediate'],intermediate_formula=put(iclauses[n]),canonical_aligned_formula=put(cclauses[n]),required_arrow=put(LEAVES['gamma'+str(n)]),literal_identity=iclauses[n]==cclauses[n],alpha_equivalent=norm(iclauses[n])==norm(cclauses[n]))
assert len(terms)<50000 and time.monotonic()-START<25
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_ONLY_CANONICAL_OUTPUT_P_INTAKE','intake_script_sha256':sha(Path(__file__)),'independent_source_setup_sha256':sha(BASE),'grammar_reader_sha256':sha(GRAM),'source_inputs':g['inputs'],'semantic_source_pins':semantic_pins,'canonical_C1_to_U_path':g['path'],'source_positions':{'canonical_C1':9457,'canonical_U':9325,'canonical_output_P':9292,'intermediate_output_P':2923,'canonical_fields':[1619,2089,5288,8325,9286],'intermediate_fields':[26,31,542,1928,2917]},'parent_U_direction':'IntermediateU implies CanonicalU9325','output_P_direction':'IntermediateOutputP2923 implies CanonicalOutputP9292','U_polarity_paths':paths,'existing_four_domain_directions':domain_correspondence,'shared_U_output_witnesses':[31,32],'output_P_free_labels':[1,31],'target_outer_formula_alignment':[[33,28],[34,29]],'outer_alignment_is_unproved':True,'source_capture_events':g['captures'],'P0_free_labels':[1,28],'P0_support_substitution_is_literal_identity':True,'guard_polarity':'retained canonical Well/Subset and domain guards imply their intermediate counterparts','subsets':subsets,'eleven_clauses':parsed,'accepted_input_P_clause_comparison':sorted(accepted,key=lambda x:x['index']),'exact_saved_export_matches':exact,'exact_reverse_direction_matches_not_usable':reverse_matches,'saved_export_inventory':inventory,'skipped_artifacts':skipped,'exact_domain_schema_instances':domain_calls,'definitions':definitions,'terms':terms,'native_obligations':['Pay target outer reverse binder transports33/34 versus28/29; formula alignment alone proves nothing.','Prove canonical-aligned Well -> intermediateWell542 and canonical-aligned Subset -> intermediateSubset1928.','Replay and compose the four exact domain schema instances.','Prove each intermediate P0 clause -> canonical-aligned P0 clause, then consume eleven implications in ten conjunction maps.','Assemble guards, quantifiers and target outer reverse transports with exact endpoints; then integrate under the same U output witnesses31/32.'],'scope':'Source formulas, syntax identities, alpha shape comparisons and saved export inventory only. No proof production or native replay. No complete P/U/X0, machine or kernel claim. Alpha-equivalent formulas and opposite-direction exports are not paid proofs.','elapsed_seconds':time.monotonic()-START}
raw=(json.dumps(out,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
op=HERE/'output-p-intake.json';assert not op.exists();op.write_bytes(raw)
print(json.dumps({'status':out['status'],'seconds':out['elapsed_seconds'],'bytes':len(raw),'terms':len(terms),'clause_indices':[x['index']for x in parsed],'accepted_input_exact_matches':[x['index']for x in accepted if x['exact_output_P_clause_match']],'input_reverse_alpha_correspondence':[x['index']for x in accepted if x['shape_matches_reverse_after_free_relation_correspondence']],'exact_matches':exact,'exact_reverse_matches':reverse_matches,'inventory_files':len(inventory),'skipped':skipped},indent=2))
