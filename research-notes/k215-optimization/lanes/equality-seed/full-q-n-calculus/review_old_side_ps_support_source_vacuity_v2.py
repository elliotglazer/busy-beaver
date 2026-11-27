"""One bounded independent source/native audit of old-PS source vacuity."""
from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
SELF=Path(__file__).resolve();START=time.monotonic();H=SELF.parent
seed=H/'review_old_side_ps_support_transport.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='22a212f5b9d3e1671300680faf7707e2078291f5df3c3f8b34ec5076eea9734e'
# Read-only source recovery before the sibling's native replay.
exec(compile(seed.read_text(encoding='utf-8-sig').split('\nreader=M/')[0],str(seed),'exec'),globals())
CP='88cc870011694c9d1ca10df15e57ddcaccb6d1f57bcb9bef661ce93e79f68a9a'
c=load(M/'native-old-side-ps-support20-to21-source-vacuity-certificate.json',CP)
assert hashlib.sha256((M/'native-old-side-ps-support20-to21-source-vacuity-proof.txt').read_bytes()).hexdigest()=='9c7866e5fdcfd8d67f5e01e354c3186ea1ccc0b89f16b53da8745fa17f552ba2'
assert 21 not in fv(BODY)and 21 in labs(BODY)
@lru_cache(None)
def q21(j):
 a=t[j]
 if a[0]=='I':return q21(a[1])|q21(a[2])
 if a[0]=='Q':return q21(a[2])|(frozenset({j})if t[a[1]]==('NUM',21)else frozenset())
 return frozenset()
qs=q21(BODY);assert len(qs)==8 and qs==q21(p02)
indices=[k for k,g in enumerate(clauses(p02))if q21(g)];assert indices==[0,1,2,3,6,7,8,9]
pairs=[]
for q in sorted(qs):
 b=t[q][2];assert max(labs(b)|{21})==100 and 101 not in labs(q)
 f=Q(101,sub(b,21,101));assert 21 not in fv(f);pairs.append((q,f))
NAME='oldSidePSSupport20To21SourceVacuity';EXPECTED=I(BODY,Q(21,BODY))
POS={'source_PS':1071,'selected_Q20':1069,'source_body':1068,'unchanged_source_P0':1065,'target_PS':7436}
def source_check(z):
 assert z['format']=='native-old-side-ps-support20-to21-source-vacuity-v1'
 assert z['source_specialization_sha256']==SP and z['C1_witness_sha256']==WP and z['parent_certificate_sha256']==BP
 assert z['templates'][:97]==base['templates']and z['terms'][:len(base['terms'])]==base['terms']and len(z['templates'])==98
 assert len(z['terms'])<=50000 and z['roots']==[NAME]and z['source_positions']==POS
 r=z['templates'][-1];iz=import_terms(z)
 assert r['name']==NAME and r['parameters']==[]and r['guards']==[]and iz(r['output'])==EXPECTED
 assert len(r['proof'])==6478 and set(row['rule']for row in r['proof'])=={'CALL','GEN','MP','SYM'}
 for k,v in {'SourceBody':BODY,'TargetBody':TARGET,'UnchangedSourceP0':p02,'SourcePS':ps2,'TargetC1PS':ps1}.items():assert iz(z['definitions'][k])==v
 for a,b in r['disequalities']:
  aa,bb=z['terms'][a],z['terms'][b];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1]
 reachable=set();todo=[len(r['proof'])-1]
 while todo:
  j=todo.pop()
  if j in reachable:continue
  reachable.add(j);row=r['proof'][j]
  deps=row['args']if row['rule']=='MP'else([row['args'][1]]if row['rule']=='GEN'else[])
  for k in deps:assert type(k)is int and 0<=k<j;todo.append(k)
 formulas={iz(r['proof'][j]['formula'])for j in reachable};found=[];reverse_gen=[]
 calls=[(j,row)for j,row in enumerate(r['proof'])if row['rule']=='CALL'and row['args'][0]=='vacuityThroughRetract']
 assert len(calls)==8
 for j,row in calls:
  assert j in reachable
  v,a,b=map(iz,row['args'][1]);assert v==num(21)and (a,b)in pairs
  fwd=I(a,b);rev=I(b,a);vac=I(b,Q(21,b));grev=Q(21,rev);answer=I(a,Q(21,a))
  assert {fwd,rev,vac,grev,answer}<=formulas
  assert iz(row['formula'])==I(fwd,I(vac,I(grev,answer)))
  gs=[k for k in reachable if r['proof'][k]['rule']=='GEN'and iz(r['proof'][k]['formula'])==grev];assert gs
  for k in gs:
   v0,p=r['proof'][k]['args'];assert iz(v0)==num(21)and iz(r['proof'][p]['formula'])==rev
  found.append((a,b));reverse_gen.append(gs[0])
 assert sorted(found)==sorted(pairs)
 return reverse_gen
reverse_gen=source_check(c)
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
rb=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
assert time.monotonic()-START<20
native_start=time.monotonic();done,sz,dp,counts=replay(c);assert not counts.get('CODE_ALIAS_R00',0)
positive_seconds=time.monotonic()-native_start;negative=[]
def reject(label,edit,direct=False):
 assert time.monotonic()-START<20
 z=copy.deepcopy(c);edit(z)
 try:
  if not direct:source_check(z)
  replay(z)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
reject('changed source pin',lambda z:z.__setitem__('source_specialization_sha256','0'*64))
reject('source-target body confusion',lambda z:z['definitions'].__setitem__('SourceBody',z['definitions']['TargetBody']))
reject('missing representative guard',lambda z:z['templates'][-1]['disequalities'].pop(20),True)
reject('invented semantic absence rule',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','FREE_VARIABLE_ABSENT'),True)
reject('open hypothesis',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
mi=next(j for j,row in enumerate(c['templates'][-1]['proof'])if row['rule']=='MP')
reject('self MP',lambda z:z['templates'][-1]['proof'][mi]['args'].__setitem__(0,mi),True)
gi=reverse_gen[0];reject('future reverse-alpha GEN',lambda z:z['templates'][-1]['proof'][gi]['args'].__setitem__(1,gi),True)
ri=next(j for j,row in enumerate(c['templates'][-1]['proof'])if row['rule']=='CALL'and row['args'][0]=='vacuityThroughRetract')
reject('unpaid modal4 replacement',lambda z:z['templates'][-1]['proof'][ri]['args'].__setitem__(0,'assumedModal4'),True)
def add(z,a):z['terms'].append(a);return len(z['terms'])-1
def endpoint(z,kind):
 a=z['definitions']['SourceBody'];b=z['definitions']['TargetBody'];numids={v[1]:j for j,v in enumerate(z['terms'])if v[0]=='NUM'}
 if kind=='wrong_gen':z['templates'][-1]['proof'][gi]['args'][0]=numids[101];return
 if kind=='target':f=add(z,['I',b,add(z,['Q',numids[20],b])])
 elif kind=='alpha':f=add(z,['I',add(z,['Q',numids[20],a]),add(z,['Q',numids[21],b])])
 else:f=add(z,['Q',numids[21],a])
 z['templates'][-1]['output']=f
for kind in ('wrong_gen','target','alpha','unconditional'):reject(kind+' overclaim',lambda z,k=kind:endpoint(z,k),True)
assert len(t)<=50000 and time.monotonic()-START<25
report={'status':'INDEPENDENT_FINITE_NATIVE_PASS','certificate_sha256':CP,'source_positions':POS,'source_free_labels':sorted(fv(BODY)),'bound21_clause_indices':indices,'actual_same_binder_retracts':8,'fresh_label':101,'all_forward_reverse_fresh_vacuity_reverseGEN_and_result_rows_reachable':True,'native_templates':len(done),'root_rows':6478,'literal_guards':len(c['templates'][-1]['disequalities']),'negative_controls':negative,'positive_native_seconds':positive_seconds,'total_seconds':time.monotonic()-START,'prior_source_only_failed_seconds':0.992,'reader_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'native_reader_sha256':RP,'terms_in_certificate':len(c['terms']),'working_source_terms':len(t),'scope':'Exact source-vacuity C1068 -> Q21 C1068 only. Support-alpha and full PS remain separate finite assembly obligations.'}
rp=H/'old-side-ps-support-source-vacuity-independent-check.json'
with rp.open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
rh=hashlib.sha256(rp.read_bytes()).hexdigest()
note=f'''Independent old-side PS source-vacuity review: PASS

Current certificate {CP} and current note9c7866e5 were re-read and checked. The interrupted reviewer file and outputs did not exist, and no native replay had begun before this single guarded review run.

The exact conclusion is C1068 -> Q21 C1068. I recovered C through the actual specialized-C2 U input PS1071 and selected Q20 node1069. Free labels are1,17,20,40. Bound21 occurs in exactly eight distinct Q21 subformulas in source P0 clauses0,1,2,3,6,7,8,9. Label absence is not an available shortcut.

For each Q21 B, independent capture-safe source substitution constructs Q101 S(B,21,101); the local maximum is100. The actual proof has exactly eight reachable vacuityThroughRetract CALLs with these pairs. For each, the forward and reverse alpha arrows, freshened formula vacuity, actual GEN21 of the reverse implication and local result all occur in the final proof's dependency closure. Thus the consumption audit checks the actual alpha/retract derivations, not branch counters or an assumed modal4 theorem.

All98 native templates were replayed with the unchanged strict Q218 reader. The97-template prefix is literal. The new6478 rows are closed CALL/GEN/MP plus one unchanged primitive SYM, with41 true numeral inequalities. No R00 alias, open hypothesis, arbitrary substitution or semantic absence rule was added. No sibling proof or review receipt is imported as a premise.

The v1 reviewer stopped during source checks before native replay because its rule-kind list omitted the actual primitive SYM row. That failed run took0.992 seconds. V2 adds only that already-supported rule to its source-audit list; the native reader and proof bytes are unchanged. This bounded corrected run included source checks, complete native replay and{len(negative)} targeted negative controls, taking{report['total_seconds']:.3f} seconds. Combined validation time is {report['total_seconds']+0.992:.3f} seconds. Positive native replay took{positive_seconds:.3f} seconds. All inputs stayed below3MiB and all term pools below50k. No heavy aggregate was split, no local Lean or proof-tree expansion ran, and no remote validation is required for this component.

Reader {SELF.name}, SHA256 {report['reader_sha256']}.
Receipt {rp.name}, SHA256 {rh}.

Accepted scope is source vacuity only. The quantified support-alpha consumer, guarded whole PS, U/X0 and kernel formalization remain separate. No correction required. No dependent construction was performed.
'''
np=H/'old-side-ps-support-source-vacuity-independent-review.txt'
with np.open('x',encoding='utf-8')as f:f.write(note)
print(json.dumps({'status':report['status'],'total_seconds':report['total_seconds'],'positive_native_seconds':positive_seconds,'negatives':len(negative),'review_sha256':hashlib.sha256(np.read_bytes()).hexdigest(),'receipt_sha256':rh,'reader_sha256':report['reader_sha256']},indent=2))
