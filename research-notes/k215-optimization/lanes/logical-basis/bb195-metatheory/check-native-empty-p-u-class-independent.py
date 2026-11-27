"""Refute-first independent same-witness P/U/Class check; no proof expansion."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;R=H.parents[2];I=R/'review/q218-u-integration'
pins={'final':(I/'native-empty-p-u-class-certificate.json','4b8087d97d080dfc85aeb8f3d6475bbcc41e8de803cc8601d0159b37fb30f433'),'PU':(I/'native-empty-p-u-domain-certificate.json','0c49267cd2c5deaf6035cbbe401f41c68029a63381106523a6d110e41f532694'),'class':(H/'native-empty-p-class-certificate.json','6c1561456c4bd64ab8d893c77307e42fe9e72256d8d0d0efe3124f3daed3fb2a')}
data={}
for key,(p,h) in pins.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h;data[key]=json.loads(p.read_text())
C=data['final'];PU=data['PU'];Psrc=data['class'];name='emptySupportedPUClassExistsFixed'
assert C['templates'][:len(PU['templates'])]==PU['templates'] and C['terms'][:len(PU['terms'])]==PU['terms']
ct=[];pool={};prior=H/'check-native-empty-union-p-witness-independent.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='a583b16f704dfec39ac14415902d21f08e16be50e6058094434c266cca17fb40'
keep={'mk','canon','i','q','r','neg','ex','And','Iff','D','All','free','sub','source_def','app','well','normalize_schema'}
exec(compile(ast.Module(body=[n for n in ast.parse(prior.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in keep],type_ignores=[]),str(prior)+'-definitions','exec'))
cm=canon(C['terms']);bm=canon(PU['terms']);pm=canon(Psrc['terms']);N=lambda n:mk('NUM',n);F=N(1)
def Nb(a,b):return And(q(100,Iff(r(a,100),r(b,100))),q(100,Iff(r(100,a),r(100,b))))
Class=All(6,All(7,i(app(3,6,7),Nb(6,7))))
NA=All(6,All(7,neg(app(3,6,7))))
P=bm[PU['definitions']['P_row3']];U=bm[PU['definitions']['U_row3']]
OldInner=And(D(14),And(well(3,14),And(P,And(U,NA))))
OldRow=And(D(3),ex(14,OldInner));NewInner=And(D(14),And(well(3,14),And(P,And(U,And(Class,NA)))))
NewRow=And(D(3),ex(14,NewInner));Expected=ex(3,NewRow)
assert bm[PU['definitions']['PU_support_body']]==OldInner and bm[PU['definitions']['PU_row_body']]==OldRow
assert cm[C['definitions']['Class_row3']]==Class and cm[C['definitions']['PUClass_support_body']]==NewInner and cm[C['definitions']['PUClass_row_body']]==NewRow
root=C['templates'][-1];cs=C['templates'][-2];oldcs=next(s for s in Psrc['templates'] if s['name']=='emptyApplicationsAreClassFixed')
assert root['name']==name and cm[root['output']]==Expected and root['parameters']==root['guards']==[]
assert free(Expected)=={1} and free(Class)=={1,3}
assert normalize_schema(cs,cm)==normalize_schema(oldcs,pm) and cm[cs['output']]==i(NA,Class)
assert cs['parameters']==cs['guards']==cs['disequalities']==[]
assert C['parent_certificate_sha256']==pins['PU'][1] and C['class_supplier_sha256']==pins['class'][1]
# There is one actual same-witness PU source, and no separate class existence source.
actuals=[rr for rr in root['proof'] if rr['rule']=='CALL' and rr['args'][0].startswith('emptySupported')]
assert len(actuals)==1 and actuals[0]['args'][0]=='emptySupportedPURelationExistsFixed'
classcalls=[rr for rr in root['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptyApplicationsAreClassFixed'];assert len(classcalls)==1
priorroot=next(s for s in PU['templates'] if s['name']=='emptySupportedPURelationExistsFixed')
assert {tuple(sorted((cm[a],cm[b]))) for a,b in root['disequalities']}=={tuple(sorted((bm[a],bm[b]))) for a,b in priorroot['disequalities']}
for a,b in root['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['check']
negative=[]
for mode in ('unrelated_class_existence','unproved_class','wrong_class_row','omit_P','omit_U','omit_NoApp','wrong_support_map','wrong_row_map','open_HYP','missing_guard'):
 bad=copy.deepcopy(C);s=bad['templates'][-1];ts=bad['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(k,*a):
  t=(k,*a)
  if t not in ix:ix[t]=len(ts);ts.append(list(t))
  return ix[t]
 def replace(a,old,new):
  if a==old:return new
  t=ts[a]
  return term(t[0],replace(t[1],old,new),replace(t[2],old,new)) if t[0] in ('I','Q','R','E') else a
 replace=lru_cache(None)(replace)
 if mode=='unrelated_class_existence':next(rr for rr in s['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptySupportedPURelationExistsFixed')['args'][0]='emptySupportedPClassExistsFixed'
 elif mode=='unproved_class':bad['templates'][-2]['output']=C['definitions']['Class_row3']
 elif mode=='wrong_class_row':s['output']=replace(s['output'],C['definitions']['Class_row3'],replace(C['definitions']['Class_row3'],term('NUM',3),term('NUM',14)))
 elif mode in ('omit_P','omit_U','omit_NoApp'):
  target={'omit_P':C['definitions']['P_row3'],'omit_U':C['definitions']['U_row3'],'omit_NoApp':C['definitions']['NoApp_empty3']}[mode]
  s['output']=replace(s['output'],target,term('I',term('NUM',1),term('NUM',1)))
 elif mode in ('wrong_support_map','wrong_row_map'):
  a,b=(14,3) if mode=='wrong_support_map' else (3,14)
  next(rr for rr in s['proof'] if rr['rule']=='GEN' and ts[rr['args'][0]]==['NUM',a])['args'][0]=term('NUM',b)
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 else:s['disequalities']=s['disequalities'][1:]
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
proved,sizes,depths,counts=replay(C)
assert len(proved)==118
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SAME_WITNESS_PU_CLASS_PASS','pins':{k:h for k,(p,h) in pins.items()},'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(proved),'literal_parent_templates':len(PU['templates']),'root_rows':len(root['proof']),'root_guards':len(root['disequalities']),'root_tree_nodes':sizes[name],'root_tree_depth':depths[name],'final_free_labels':sorted(free(Expected)),'actual_source_calls':[r['args'][0] for r in actuals],'negative_controls':negative,'scope':'Adds Cl to the very same actual supported P/U/NoApp witness. Does not prove its EmptyClass diagonal, cardinal D, J or Zero.'}
out=H/'native-empty-p-u-class-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
