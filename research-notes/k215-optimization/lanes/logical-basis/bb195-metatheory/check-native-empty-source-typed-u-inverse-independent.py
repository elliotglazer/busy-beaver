"""Independent paid-substitution/transpose/same-witness typed inverse review."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];J=W/'review/q218-u-integration';start=time.monotonic()
pins={'certificate':(J/'native-empty-source-typed-u-inverse-certificate.json','f5b2bb840d39ae21fc4f3e67848bf4c143dc8c582f17c71d754aadf7493d0e0e'),'parent':(J/'native-empty-p-u-empty-class-certificate.json','9c1e379f18933c1f1c4ae94d2047a4f5d1d39422645748c7b92f307a015f58b4'),'source_lemmas':(H/'native-empty-bijection-target-certificate.json','fb8cd46e4fc7a39d3778e5b8d3c506ff92a951b228f65610f176e51406576798'),'definitions':(H/'native-empty-p-domain-certificate.json','845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042')}
data={}
for k,(p,h) in pins.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h;data[k]=json.loads(p.read_text())
C=data['certificate'];Parent=data['parent'];Src=data['source_lemmas'];Psrc=data['definitions'];assert len((J/'native-empty-source-typed-u-inverse-certificate.json').read_bytes())<3*1048576
assert C['templates'][:120]==Parent['templates'] and C['terms'][:len(Parent['terms'])]==Parent['terms'];assert C['parent_certificate_sha256']==pins['parent'][1] and C['empty_target_supplier_sha256']==pins['source_lemmas'][1]
ct=[];pool={};p=H/'check-native-empty-union-p-witness-independent.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='a583b16f704dfec39ac14415902d21f08e16be50e6058094434c266cca17fb40'
keep={'mk','canon','i','q','r','neg','ex','And','Iff','D','All','free','sub','source_def','app','normalize_schema'}
exec(compile(ast.Module(body=[n for n in ast.parse(p.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in keep],type_ignores=[]),str(p)+'-definitions','exec'))
cm=canon(C['terms']);bm=canon(Parent['terms']);sm=canon(Src['terms']);pm=canon(Psrc['terms']);N=lambda n:mk('NUM',n);F=N(1)
def Nb(a,b):return And(q(100,Iff(r(a,100),r(b,100))),q(100,Iff(r(100,a),r(100,b))))
def Bij(f,x,y):
 ran=All(6,All(7,i(app(f,6,7),And(app(x,6,6),app(y,7,7)))))
 unique=All(13,i(app(f,6,13),Nb(13,7)))
 total=All(6,i(app(x,6,6),ex(7,And(D(7),And(app(f,6,7),unique)))))
 inj=All(6,All(7,i(app(f,6,7),All(13,i(app(f,13,7),Nb(13,6))))))
 onto=All(7,i(app(y,7,7),ex(6,And(D(6),app(f,6,7)))))
 return And(And(ran,total),And(inj,onto))
ECX=All(6,neg(app(11,6,6)));ECY=All(7,neg(app(12,7,7)));NH=All(6,All(7,neg(app(3,6,7))));NF=All(6,All(7,neg(app(31,6,7))))
BIJF=Bij(31,11,12);BIJ3=Bij(3,11,12);BIJH=Bij(3,12,11);HYP=And(ECX,BIJF)
NT=All(6,All(7,neg(app(3,7,6))));INV=All(6,All(7,Iff(app(3,7,6),app(31,6,7))))
oldi=bm[Parent['definitions']['PUEmptyClass_support_body']];oldr=bm[Parent['definitions']['PUEmptyClass_row_body']];assert oldr==And(D(3),ex(14,oldi))
newi=And(oldi,And(BIJH,INV));newr=And(D(3),ex(14,newi));goal=i(HYP,ex(3,newr))
for k,a in {'EmptyClass_X11':ECX,'EmptyClass_Y12':ECY,'Bij_f31_X11_Y12':BIJF,'NoApp_f31':NF,'NoApp_h3_transpose':NT,'Bij_h3_Y12_X11':BIJH,'Inverse_h3_f31':INV,'SourcePremise':HYP,'Inverse_support_body':newi,'Inverse_row_body':newr}.items():assert cm[C['definitions'][k]]==a,k
for k,a in Parent['definitions'].items():assert cm[C['definitions'][k]]==bm[a]
by={s['name']:s for s in C['templates']};srcnames=['emptyClassForcesRangeGraphEmptyFixed','emptyClassForcesFunctionGraphEmptyFixed','emptyGraphHasNoPreimageFixed','emptySurjectionHasEmptyTargetFixed','emptyBijectionHasEmptyTargetFixed']
for n in srcnames:assert normalize_schema(by[n],cm)==normalize_schema(next(s for s in Src['templates'] if s['name']==n),sm)
newnames=['emptyBijectionF31HasEmptyGraphAndTargetFixed','emptyGraphHasEmptyTransposeFixed','emptyGraphIsReverseBijectionFixed','emptyGraphsGiveInverseFixed','emptySourceHasTypedUInverseWitnessFixed']
expected=[i(HYP,And(NF,ECY)),i(NH,NT),i(NH,i(ECX,i(ECY,BIJH))),i(NF,i(NH,INV)),goal]
for n,a in zip(newnames,expected):
 s=by[n];assert cm[s['output']]==a and s['parameters']==s['guards']==[]
 for u,v in s['disequalities']:assert C['terms'][u][0]==C['terms'][v][0]=='NUM' and C['terms'][u][1]!=C['terms'][v][1]
 assert not any(rr['rule'] in ('HYP','SUBST','CODE_ALIAS_R00') for rr in s['proof'])
# Inspect actual combined-source GEN3 and UI(3,31,A,B).
source=by[newnames[0]];A=i(And(ECX,BIJ3),And(NH,ECY));B=expected[0]
assert any(rr['rule']=='GEN' and C['terms'][rr['args'][0]]==['NUM',3] and cm[rr['formula']]==q(3,A) for rr in source['proof'])
assert any(rr['rule']=='CALL' and rr['args'][0]=='nativeSpecializationQuantifiedInputs' and [C['terms'][j][1] for j in rr['args'][1][:2]]==[3,31] and tuple(cm[j] for j in rr['args'][1][2:])==(A,B) for rr in source['proof'])
# The three alpha stages and final relative-quantifier commute must occur
# as actual proved implications, preserving the reversed graph orientation.
tr=by[newnames[1]];n1=All(6,All(33,neg(app(3,6,33))));n2=All(7,All(33,neg(app(3,7,33))));n3=All(7,All(6,neg(app(3,7,6))))
forms={cm[rr['formula']] for rr in tr['proof']}
assert all(t in forms for t in (i(NH,n1),i(n1,n2),i(n2,n3),i(n3,NT)))
uis=[]
for rr in tr['proof']:
 if rr['rule']=='CALL' and rr['args'][0]=='nativeSpecializationQuantifiedInputs':uis.append(tuple(C['terms'][j][1] for j in rr['args'][1][:2]))
assert set(uis)=={(7,33),(6,7),(33,6)} and any(rr['rule']=='H2' and [C['terms'][j][1] for j in rr['args'][:2]]==[7,6] for rr in tr['proof'])
rev=by[newnames[2]];rpairs={tuple(C['terms'][j][1] for j in rr['args'][1][:2]) for rr in rev['proof'] if rr['rule']=='CALL' and rr['args'][0]=='nativeSpecializationQuantifiedInputs'};assert rpairs=={(6,7),(7,6)}
root=by[newnames[-1]];sources=[rr for rr in root['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptySupportedPUEmptyClassExistsFixed'];assert len(sources)==1 and sources[0]['args'][1:]==[[],[]]
maps=[rr for rr in root['proof'] if rr['rule']=='CALL' and rr['args'][0]=='conditionalExistentialMapWithVacuity'];assert len(maps)==2
assert {C['terms'][rr['args'][1][0]][1]:tuple(cm[j] for j in rr['args'][1][1:]) for rr in maps}=={14:(HYP,oldi,newi),3:(HYP,oldr,newr)}
assert free(HYP)=={1,11,12,31} and free(goal)=={1,11,12,31}
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['check'];done,sizes,depths,counts=replay(C);assert len(done)==130
negative=[]
for mode in ('wrong_source_GEN','wrong_UI_target','wrong_alpha_middle','wrong_H2','wrong_reverse_domain','wrong_inverse_orientation','weaker_source','wrong_support_map','wrong_row_map','omit_empty','omit_bij','omit_retained_body','open_HYP','self_MP','missing_guard'):
 assert time.monotonic()-start<24
 d=copy.deepcopy(C);bb={s['name']:s for s in d['templates']};ss=bb[newnames[-1]];ts=d['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*t):
  if t not in ix:ix[t]=len(ts);ts.append(list(t))
  return ix[t]
 @lru_cache(None)
 def replace(j,a,b):
  if j==a:return b
  z=ts[j];return term(z[0],replace(z[1],a,b),replace(z[2],a,b)) if z[0] in ('I','Q','R','E') else j
 if mode=='wrong_source_GEN':next(rr for rr in bb[newnames[0]]['proof'] if rr['rule']=='GEN' and ts[rr['args'][0]]==['NUM',3])['args'][0]=term('NUM',31)
 elif mode=='wrong_UI_target':next(rr for rr in bb[newnames[0]]['proof'] if rr['rule']=='CALL' and rr['args'][0]=='nativeSpecializationQuantifiedInputs')['args'][1][1]=term('NUM',3)
 elif mode=='wrong_alpha_middle':next(rr for rr in bb[newnames[1]]['proof'] if rr['rule']=='CALL' and rr['args'][0]=='nativeSpecializationQuantifiedInputs' and ts[rr['args'][1][1]]==['NUM',33])['args'][1][1]=term('NUM',6)
 elif mode=='wrong_H2':next(rr for rr in bb[newnames[1]]['proof'] if rr['rule']=='H2')['args'][:2]=[term('NUM',6),term('NUM',7)]
 elif mode=='wrong_reverse_domain':bb[newnames[2]]['output']=replace(bb[newnames[2]]['output'],C['definitions']['Bij_h3_Y12_X11'],C['definitions']['Bij_f31_X11_Y12'])
 elif mode=='wrong_inverse_orientation':bb[newnames[3]]['output']=replace(bb[newnames[3]]['output'],C['definitions']['Inverse_h3_f31'],C['definitions']['NoApp_h3_transpose'])
 elif mode=='weaker_source':next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptySupportedPUEmptyClassExistsFixed')['args'][0]='emptySupportedPUClassExistsFixed'
 elif mode in ('wrong_support_map','wrong_row_map'):
  n,m=(14,3) if mode=='wrong_support_map' else (3,14);next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]=='conditionalExistentialMapWithVacuity' and ts[rr['args'][1][0]]==['NUM',n])['args'][1][0]=term('NUM',m)
 elif mode in ('omit_empty','omit_bij'):ss['output']=term('I',C['definitions']['Bij_f31_X11_Y12' if mode=='omit_empty' else 'EmptyClass_X11'],ts[ss['output']][2])
 elif mode=='omit_retained_body':ss['output']=replace(ss['output'],C['definitions']['PUEmptyClass_support_body'],term('I',term('NUM',1),term('NUM',1)))
 elif mode=='open_HYP':ss['proof'][0]['rule']='HYP'
 elif mode=='self_MP':
  j=next(j for j,rr in enumerate(ss['proof']) if rr['rule']=='MP');ss['proof'][j]['args'][0]=j
 else:ss['disequalities']=ss['disequalities'][1:]
 try:replay(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SAME_WITNESS_TYPED_U_INVERSE_PASS','pins':{k:h for k,(p,h) in pins.items()},'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'literal_parent_templates':120,'exact_imported_source_rows':sum(len(by[n]['proof']) for n in srcnames),'paid_source_UI':[3,31],'transpose_UI':uis,'transpose_H2':[7,6],'reverse_bijection_UI':sorted(rpairs),'same_actual_witness_calls':1,'root_rows':len(root['proof']),'root_guards':len(root['disequalities']),'final_free_labels':sorted(free(goal)),'negative_controls':negative,'elapsed_seconds':time.monotonic()-start,'scope':'Actual old fixed-label U inverse with exact reversed edge equation and same witness. No full hygienic X0/cardinal D/J or kernel theorem.'}
out=H/'native-empty-source-typed-u-inverse-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
