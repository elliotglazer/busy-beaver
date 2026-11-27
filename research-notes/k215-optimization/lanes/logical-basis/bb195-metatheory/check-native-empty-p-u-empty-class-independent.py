"""Independent retained-AS-empty witness review for the P/U empty-class package."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;R=H.parents[2];I=R/'review/q218-u-integration'
pins={'final':(I/'native-empty-p-u-empty-class-certificate.json','9c1e379f18933c1f1c4ae94d2047a4f5d1d39422645748c7b92f307a015f58b4'),'PUClass':(I/'native-empty-p-u-class-certificate.json','4b8087d97d080dfc85aeb8f3d6475bbcc41e8de803cc8601d0159b37fb30f433'),'diagonal':(H/'native-empty-p-class-certificate.json','6c1561456c4bd64ab8d893c77307e42fe9e72256d8d0d0efe3124f3daed3fb2a')}
data={}
for k,(p,h) in pins.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h;data[k]=json.loads(p.read_text())
C=data['final'];Parent=data['PUClass'];Psrc=data['diagonal'];name='emptySupportedPUEmptyClassExistsFixed'
assert C['templates'][:118]==Parent['templates'] and C['terms'][:len(Parent['terms'])]==Parent['terms']
ct=[];pool={};prior=H/'check-native-empty-union-p-witness-independent.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='a583b16f704dfec39ac14415902d21f08e16be50e6058094434c266cca17fb40'
keep={'mk','canon','i','q','r','neg','ex','And','Iff','D','All','free','sub','source_def','app','well','normalize_schema'}
exec(compile(ast.Module(body=[n for n in ast.parse(prior.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in keep],type_ignores=[]),str(prior)+'-definitions','exec'))
cm=canon(C['terms']);bm=canon(Parent['terms']);pm=canon(Psrc['terms']);N=lambda n:mk('NUM',n);F=N(1)
def Nb(a,b):return And(q(100,Iff(r(a,100),r(b,100))),q(100,Iff(r(100,a),r(100,b))))
Cl=All(6,All(7,i(app(3,6,7),Nb(6,7))));NA=All(6,All(7,neg(app(3,6,7))))
EC=All(6,neg(app(3,6,6)));Empty=All(5,neg(r(3,5)))
P=bm[Parent['definitions']['P_row3']];U=bm[Parent['definitions']['U_row3']]
Inner=And(D(14),And(well(3,14),And(P,And(U,And(Cl,And(EC,NA))))))
Row=And(D(3),ex(14,Inner));Expected=ex(3,Row)
for k,v in [('Class_row3',Cl),('NoApp_empty3',NA),('Empty_AS_row3',Empty),('EmptyClass_row3',EC),('PUEmptyClass_support_body',Inner),('PUEmptyClass_row_body',Row)]:assert cm[C['definitions'][k]]==v,k
root=C['templates'][-1];ds=C['templates'][-2];old=next(s for s in Psrc['templates'] if s['name']=='emptyRowHasEmptyDiagonalClassFixed')
assert root['name']==name and root['parameters']==root['guards']==[] and cm[root['output']]==Expected and free(Expected)=={1}
assert normalize_schema(ds,cm)==normalize_schema(old,pm) and cm[ds['output']]==i(Empty,EC)
assert C['parent_certificate_sha256']==pins['PUClass'][1] and C['diagonal_supplier_sha256']==pins['diagonal'][1]
sourcecalls=[rr for rr in root['proof'] if rr['rule']=='CALL' and rr['args'][0] in ('asDomainEmptyAxiom','asDomainNonempty')]
assert sorted((rr['args'][0],tuple(C['terms'][a][1] for a in rr['args'][1])) for rr in sourcecalls)==[('asDomainEmptyAxiom',(1,3,5,2)),('asDomainNonempty',(1,14,2))]
assert not any(rr['rule']=='CALL' and rr['args'][0].startswith('emptySupported') for rr in root['proof'])
assert sum(rr['rule']=='CALL' and rr['args'][0]=='emptyRowHasEmptyDiagonalClassFixed' for rr in root['proof'])==1
for a,b in root['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['check']
negative=[]
for mode in ('NoApp_instead_of_Empty','wrong_diagonal_row','wrong_AS_source','wrong_support_source','omit_P','omit_U','omit_Class','omit_NoApp','omit_EmptyClass','wrong_row_GEN','wrong_support_GEN','open_HYP','drop_guard'):
 bad=copy.deepcopy(C);ss=bad['templates'][-1];ts=bad['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(k,*a):
  t=(k,*a)
  if t not in ix:ix[t]=len(ts);ts.append(list(t))
  return ix[t]
 @lru_cache(None)
 def repl(a,old,new):
  if a==old:return new
  t=ts[a]
  return term(t[0],repl(t[1],old,new),repl(t[2],old,new)) if t[0] in ('I','Q','R','E') else a
 if mode=='NoApp_instead_of_Empty':bad['templates'][-2]['output']=term('I',C['definitions']['NoApp_empty3'],C['definitions']['EmptyClass_row3'])
 elif mode=='wrong_diagonal_row':ss['output']=repl(ss['output'],C['definitions']['EmptyClass_row3'],repl(C['definitions']['EmptyClass_row3'],term('NUM',3),term('NUM',14)))
 elif mode in ('wrong_AS_source','wrong_support_source'):
  n='asDomainEmptyAxiom' if mode=='wrong_AS_source' else 'asDomainNonempty';rr=next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]==n);aa=list(rr['args'][1]);aa[1]=term('NUM',14 if mode=='wrong_AS_source' else 3);rr['args']=[n,aa,rr['args'][2]]
 elif mode.startswith('omit_'):
  k={'omit_P':'P_row3','omit_U':'U_row3','omit_Class':'Class_row3','omit_NoApp':'NoApp_empty3','omit_EmptyClass':'EmptyClass_row3'}[mode]
  ss['output']=repl(ss['output'],C['definitions'][k],term('I',term('NUM',1),term('NUM',1)))
 elif mode in ('wrong_row_GEN','wrong_support_GEN'):
  a,b=(3,14) if mode=='wrong_row_GEN' else (14,3);next(rr for rr in ss['proof'] if rr['rule']=='GEN' and ts[rr['args'][0]]==['NUM',a])['args'][0]=term('NUM',b)
 elif mode=='open_HYP':ss['proof'][0]['rule']='HYP'
 else:ss['disequalities']=ss['disequalities'][1:]
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
done,sizes,depths,counts=replay(C);assert len(done)==120
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_RETAINED_EMPTY_SAME_WITNESS_PASS','pins':{k:h for k,(p,h) in pins.items()},'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'parent_literal_templates':118,'root_rows':len(root['proof']),'root_guards':len(root['disequalities']),'root_tree_nodes':sizes[name],'root_tree_depth':depths[name],'final_free_labels':sorted(free(Expected)),'actual_sources':[(rr['args'][0],[C['terms'][a][1] for a in rr['args'][1]]) for rr in sourcecalls],'negative_controls':negative,'scope':'One actual supported P/U/Class/EmptyClass/NoApp witness from AS-empty. No NoApp-to-Empty converse, cardinal D, J or Zero claim.'}
out=H/'native-empty-p-u-empty-class-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
