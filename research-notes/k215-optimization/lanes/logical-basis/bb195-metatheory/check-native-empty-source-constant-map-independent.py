"""Independent same-witness empty-source constant-map review."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];J=W/'review/q218-u-integration';start=time.monotonic()
pins={'certificate':(J/'native-empty-source-typed-u-constant-map-certificate.json','32968b6cfcc4972141ecd02636ae3c2d004b4a02dab300dca65abe5e38be700a'),'parent':(J/'native-empty-p-u-empty-class-certificate.json','9c1e379f18933c1f1c4ae94d2047a4f5d1d39422645748c7b92f307a015f58b4'),'function':(J/'native-empty-source-typed-u-composition-certificate.json','e9215ffe5323431d63b80a01915a2b6bc904a9f2ac8994e7d7a7feba66756bca'),'definitions':(H/'native-empty-p-domain-certificate.json','845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042')}
data={}
for k,(p,h) in pins.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h;data[k]=json.loads(p.read_text())
C=data['certificate'];Parent=data['parent'];Fun=data['function'];Psrc=data['definitions']
assert C['templates'][:120]==Parent['templates'] and C['terms'][:len(Parent['terms'])]==Parent['terms']
assert C['parent_certificate_sha256']==pins['parent'][1] and C['empty_function_supplier_sha256']==pins['function'][1]
ct=[];pool={};p=H/'check-native-empty-union-p-witness-independent.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='a583b16f704dfec39ac14415902d21f08e16be50e6058094434c266cca17fb40'
keep={'mk','canon','i','q','r','neg','ex','And','Iff','D','All','free','sub','source_def','app','normalize_schema'}
exec(compile(ast.Module(body=[n for n in ast.parse(p.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in keep],type_ignores=[]),str(p)+'-definitions','exec'))
cm=canon(C['terms']);bm=canon(Parent['terms']);fm=canon(Fun['terms']);pm=canon(Psrc['terms']);N=lambda n:mk('NUM',n);F=N(1)
def Nb(a,b):return And(q(100,Iff(r(a,100),r(b,100))),q(100,Iff(r(100,a),r(100,b))))
EC=All(6,neg(app(11,6,6)));NH=All(6,All(7,neg(app(3,6,7))))
RAN=All(6,All(7,i(app(3,6,7),And(app(11,6,6),app(12,7,7)))))
UNQ=All(13,i(app(3,6,13),Nb(13,7)))
TOT=All(6,i(app(11,6,6),ex(7,And(D(7),And(app(3,6,7),UNQ)))))
FH=And(RAN,TOT);CONST=All(6,i(app(11,6,6),app(3,6,34)))
oldi=bm[Parent['definitions']['PUEmptyClass_support_body']];oldr=bm[Parent['definitions']['PUEmptyClass_row_body']]
assert oldr==And(D(3),ex(14,oldi))
newi=And(oldi,And(FH,CONST));newr=And(D(3),ex(14,newi));goal=i(EC,ex(3,newr))
for k,a in {'EmptyClass_X11':EC,'Fun_h3_X11_Y12':FH,'Constant_h3_X11_y34':CONST,'Constant_support_body':newi,'Constant_row_body':newr}.items():assert cm[C['definitions'][k]]==a,k
for k,a in Parent['definitions'].items():assert cm[C['definitions'][k]]==bm[a]
helper,root=C['templates'][-2:];oldhelper=next(s for s in Fun['templates'] if s['name']=='emptyGraphIsFunctionFromEmptyClassFixed')
assert normalize_schema(helper,cm)==normalize_schema(oldhelper,fm)
assert cm[helper['output']]==i(NH,i(EC,FH)) and cm[root['output']]==goal
assert free(EC)=={1,11} and free(goal)=={1,11,12,34} and root['parameters']==root['guards']==[]
source=[rr for rr in root['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptySupportedPUEmptyClassExistsFixed'];assert len(source)==1 and source[0]['args'][1:]==[[],[]]
maps=[rr for rr in root['proof'] if rr['rule']=='CALL' and rr['args'][0]=='conditionalExistentialMapWithVacuity'];assert len(maps)==2
actual={C['terms'][rr['args'][1][0]][1]:tuple(cm[j] for j in rr['args'][1][1:]) for rr in maps};assert actual=={14:(EC,oldi,newi),3:(EC,oldr,newr)}
assert sum(rr['rule']=='CALL' and rr['args'][0]==helper['name'] for rr in root['proof'])==1
for s in (helper,root):
 for a,b in s['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
 assert not any(rr['rule'] in ('HYP','SUBST','CODE_ALIAS_R00') for rr in s['proof'])
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['check'];done,sizes,depths,counts=replay(C);assert len(done)==122
negative=[]
for mode in ('weaker_source','wrong_function','wrong_support_map','wrong_row_map','wrong_support_GEN','wrong_row_GEN','omit_empty_source','omit_old_body','wrong_point','wrong_function_target','open_HYP','self_CALL','missing_guard'):
 assert time.monotonic()-start<24
 d=copy.deepcopy(C);ss=d['templates'][-1];ts=d['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*a):
  if a not in ix:ix[a]=len(ts);ts.append(list(a))
  return ix[a]
 @lru_cache(None)
 def replace(j,a,b):
  if j==a:return b
  z=ts[j];return term(z[0],replace(z[1],a,b),replace(z[2],a,b)) if z[0] in ('I','Q','R','E') else j
 if mode=='weaker_source':next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptySupportedPUEmptyClassExistsFixed')['args'][0]='emptySupportedPUClassExistsFixed'
 elif mode=='wrong_function':next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]==helper['name'])['args'][0]='emptyApplicationsAreClassFixed'
 elif mode in ('wrong_support_map','wrong_row_map'):
  a,b=(14,3) if mode=='wrong_support_map' else (3,14);rr=next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]=='conditionalExistentialMapWithVacuity' and ts[rr['args'][1][0]]==['NUM',a]);rr['args'][1][0]=term('NUM',b)
 elif mode in ('wrong_support_GEN','wrong_row_GEN'):
  a,b=(14,3) if mode=='wrong_support_GEN' else (3,14);next(rr for rr in ss['proof'] if rr['rule']=='GEN' and ts[rr['args'][0]]==['NUM',a])['args'][0]=term('NUM',b)
 elif mode=='omit_empty_source':ss['output']=ts[ss['output']][2]
 elif mode=='omit_old_body':ss['output']=replace(ss['output'],C['definitions']['PUEmptyClass_support_body'],term('I',term('NUM',1),term('NUM',1)))
 elif mode=='wrong_point':ss['output']=replace(ss['output'],term('NUM',34),term('NUM',35))
 elif mode=='wrong_function_target':d['templates'][-2]['output']=replace(d['templates'][-2]['output'],term('NUM',12),term('NUM',11))
 elif mode=='open_HYP':ss['proof'][0]['rule']='HYP'
 elif mode=='self_CALL':next(rr for rr in ss['proof'] if rr['rule']=='CALL')['args'][0]=ss['name']
 else:ss['disequalities']=ss['disequalities'][1:]
 try:replay(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SAME_WITNESS_TYPED_U_CONSTANT_MAP_PASS','pins':{k:h for k,(p,h) in pins.items()},'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'literal_parent_templates':120,'literal_function_helper_rows':len(helper['proof']),'actual_source_calls':1,'map_labels':sorted(actual),'root_rows':len(root['proof']),'root_guards':len(root['disequalities']),'final_free_labels':sorted(free(goal)),'tree_nodes':sizes[root['name']],'tree_depth':depths[root['name']],'negative_controls':negative,'elapsed_seconds':time.monotonic()-start,'scope':'Actual old fixed-label typed U constant map from diagonal EmptyClass only, with unrestricted target12 and point34. No hygienic-X0 transport, full X0/cardinal D/J or kernel theorem.'}
out=H/'native-empty-source-constant-map-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
