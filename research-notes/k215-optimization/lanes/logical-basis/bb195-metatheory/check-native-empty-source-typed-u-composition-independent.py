"""Independent same-witness typed-U composition native review; bounded DAG only."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];J=W/'review/q218-u-integration';start=time.monotonic()
pins={'certificate':(J/'native-empty-source-typed-u-composition-certificate.json','e9215ffe5323431d63b80a01915a2b6bc904a9f2ac8994e7d7a7feba66756bca'),'parent':(J/'native-empty-p-u-empty-class-certificate.json','9c1e379f18933c1f1c4ae94d2047a4f5d1d39422645748c7b92f307a015f58b4'),'composition':(J/'native-empty-graph-composition-certificate.json','2650e9651c0bcc8dd9c0d7b21da73f990879cd5bdb505ddfd5546e6d086d0ad5'),'function':(H/'native-empty-source-function-certificate.json','ae6510449e239887c2f73a86e60234afdbc3ae6c6fbcab88173b5ad21ab559d7'),'definitions':(H/'native-empty-p-domain-certificate.json','845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042')}
data={}
for k,(p,h) in pins.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h;data[k]=json.loads(p.read_text())
C=data['certificate'];Parent=data['parent'];Comp=data['composition'];Fun=data['function'];Psrc=data['definitions']
assert C['templates'][:120]==Parent['templates'] and C['terms'][:len(Parent['terms'])]==Parent['terms']
assert C['parent_certificate_sha256']==pins['parent'][1] and C['composition_supplier_sha256']==pins['composition'][1] and C['empty_source_function_supplier_sha256']==pins['function'][1]
ct=[];pool={};p=H/'check-native-empty-union-p-witness-independent.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='a583b16f704dfec39ac14415902d21f08e16be50e6058094434c266cca17fb40'
keep={'mk','canon','i','q','r','neg','ex','And','Iff','D','All','free','sub','source_def','app','normalize_schema'}
exec(compile(ast.Module(body=[n for n in ast.parse(p.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in keep],type_ignores=[]),str(p)+'-definitions','exec'))
cm=canon(C['terms']);bm=canon(Parent['terms']);fm=canon(Fun['terms']);km=canon(Comp['terms']);pm=canon(Psrc['terms']);N=lambda n:mk('NUM',n);F=N(1)
def Nb(a,b):return And(q(100,Iff(r(a,100),r(b,100))),q(100,Iff(r(100,a),r(100,b))))
def FunDef(f,x,y):
 ran=All(6,All(7,i(app(f,6,7),And(app(x,6,6),app(y,7,7)))))
 unq=All(13,i(app(f,6,13),Nb(13,7)))
 total=All(6,i(app(x,6,6),ex(7,And(D(7),And(app(f,6,7),unq)))))
 return And(ran,total)
NF=All(6,All(7,neg(app(31,6,7))));NH=All(6,All(7,neg(app(3,6,7))));EC=All(6,neg(app(11,6,6)))
FF=FunDef(31,11,34);FH=FunDef(3,11,12)
EY=ex(33,And(D(33),And(app(31,6,33),app(32,33,7))))
COMP=All(6,All(7,Iff(app(3,6,7),EY)))
oldi=bm[Parent['definitions']['PUEmptyClass_support_body']];oldr=bm[Parent['definitions']['PUEmptyClass_row_body']]
assert oldr==And(D(3),ex(14,oldi))
HYP=And(EC,FF);newi=And(oldi,And(FH,COMP));newr=And(D(3),ex(14,newi));goal=i(HYP,ex(3,newr))
expected={'NoApp_f31':NF,'EmptyClass_X11':EC,'Fun_f31_X11_Y34':FF,'Fun_h3_X11_Z12':FH,'Compose_g32_f31_h3':COMP,'SourcePremise':HYP,'Composition_support_body':newi,'Composition_row_body':newr}
for k,a in expected.items():assert cm[C['definitions'][k]]==a,k
for k,a in Parent['definitions'].items():assert cm[C['definitions'][k]]==bm[a]
root=C['templates'][-1];helper=C['templates'][-2]
assert cm[root['output']]==goal and root['parameters']==root['guards']==[]
assert cm[helper['output']]==i(NH,i(EC,FH))
assert free(HYP)=={1,11,31,34} and free(goal)=={1,11,12,31,32,34}
# Exact preservation of every imported composition row.
byname={s['name']:s for s in C['templates']}
for s in Comp['templates'][-2:]:assert normalize_schema(byname[s['name']],cm)==normalize_schema(s,km)
# Compare every term field, rule argument, CALL target and proof reference of
# the two instantiated function proofs, not just their endpoint formulas.
@lru_cache(None)
def rename_node(a):
 t=ct[a]
 if t[0]=='NUM':return N({3:31,12:34}.get(t[1],t[1]))
 if t[0]=='VAR':return a
 return mk(t[0],rename_node(t[1]),rename_node(t[2]))
renames={s['name']:s['name'].replace('Fixed','F31Y34Fixed') for s in Fun['templates'][-2:]}
assert C['function_instance_renaming']=={'3':31,'12':34} and C['function_instance_template_names']==renames
rem=[rename_node(a) for a in fm]
for s in Fun['templates'][-2:]:
 exp=normalize_schema(s,rem);exp['name']=renames[s['name']]
 for rr in exp['proof']:
  if rr['rule']=='CALL':rr['args'][0]=renames.get(rr['args'][0],rr['args'][0])
 assert normalize_schema(byname[exp['name']],cm)==exp
sources=[rr for rr in root['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptySupportedPUEmptyClassExistsFixed']
assert len(sources)==1 and sources[0]['args'][1:]==[[],[]]
assert cm[byname['emptySupportedPUEmptyClassExistsFixed']['output']]==ex(3,oldr)
maps=[rr for rr in root['proof'] if rr['rule']=='CALL' and rr['args'][0]=='conditionalExistentialMapWithVacuity']
assert len(maps)==2
seen={}
for rr in maps:
 a=rr['args'][1];lab=C['terms'][a[0]][1];seen[lab]=tuple(cm[t] for t in a[1:])
assert seen=={14:(HYP,oldi,newi),3:(HYP,oldr,newr)}
for s in C['templates'][120:]:
 assert s['parameters']==s['guards']==[]
 for a,b in s['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
 assert all(rr['rule'] not in ('HYP','SUBST','CODE_ALIAS_R00') for rr in s['proof'])
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['check']
done,sizes,depths,counts=replay(C);assert len(done)==126
negative=[]
for mode in ('weaker_source','wrong_function_instance','wrong_composition_supplier','wrong_support_map','wrong_row_map','drop_empty_premise','drop_function_premise','wrong_imported_GEN','open_HYP','self_MP','drop_final_guard','omit_retained_body','wrong_h_output'):
 assert time.monotonic()-start<24
 d=copy.deepcopy(C);ss=d['templates'][-1];ts=d['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*a):
  if a not in ix:ix[a]=len(ts);ts.append(list(a))
  return ix[a]
 if mode=='weaker_source':next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptySupportedPUEmptyClassExistsFixed')['args'][0]='emptySupportedPUClassExistsFixed'
 elif mode=='wrong_function_instance':next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]==renames['emptyClassForcesFunctionGraphEmptyFixed'])['args'][0]='emptyClassForcesFunctionGraphEmptyFixed'
 elif mode=='wrong_composition_supplier':next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptyGraphsGiveCompositionFixed')['args'][0]='emptyCompositionInnerBinderAlignmentFixed'
 elif mode in ('wrong_support_map','wrong_row_map'):
  n=14 if mode=='wrong_support_map' else 3
  rr=next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]=='conditionalExistentialMapWithVacuity' and ts[rr['args'][1][0]]==['NUM',n]);rr['args'][1][0]=term('NUM',3 if n==14 else 14)
 elif mode.startswith('drop_') and mode.endswith('_premise'):
  target=C['definitions']['Fun_f31_X11_Y34' if mode=='drop_empty_premise' else 'EmptyClass_X11'];ss['output']=term('I',target,ts[ss['output']][2])
 elif mode=='wrong_imported_GEN':
  imp=next(s for s in d['templates'] if s['name']==renames['emptyClassForcesRangeGraphEmptyFixed']);next(rr for rr in imp['proof'] if rr['rule']=='GEN')['args'][0]=term('NUM',34)
 elif mode=='open_HYP':ss['proof'][0]['rule']='HYP'
 elif mode=='self_MP':
  j=next(j for j,rr in enumerate(ss['proof']) if rr['rule']=='MP');ss['proof'][j]['args'][0]=j
 elif mode=='drop_final_guard':ss['disequalities']=ss['disequalities'][1:]
 elif mode=='omit_retained_body':ss['output']=C['definitions']['Fun_h3_X11_Z12']
 else:d['templates'][-2]['output']=term('I',C['definitions']['NoApp_f31'],term('I',C['definitions']['EmptyClass_X11'],C['definitions']['Fun_h3_X11_Z12']))
 try:replay(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SAME_WITNESS_TYPED_U_COMPOSITION_PASS','pins':{k:h for k,(p,h) in pins.items()},'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'literal_parent_templates':120,'imported_composition_rows':sum(len(s['proof']) for s in Comp['templates'][-2:]),'remapped_function_rows':sum(len(s['proof']) for s in Fun['templates'][-2:]),'same_actual_source_calls':len(sources),'existential_map_labels':sorted(seen),'root_rows':len(root['proof']),'root_guards':len(root['disequalities']),'root_tree_nodes':sizes[root['name']],'root_tree_depth':depths[root['name']],'final_free_labels':sorted(free(goal)),'negative_controls':negative,'elapsed_seconds':time.monotonic()-start,'scope':'Actual old-label typed U witness retaining D/Well/P/U/Class/EmptyClass/NoApp with Fun and Compose. No hygienic X0 alignment, all-X0, cardinal D/J or kernel theorem.'}
out=H/'native-empty-source-typed-u-composition-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
