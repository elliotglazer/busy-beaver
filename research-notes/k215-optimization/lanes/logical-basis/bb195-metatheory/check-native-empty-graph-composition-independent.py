"""Independent fixed-label empty-composition native certificate review."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;W=H.parents[2];J=W/'review/q218-u-integration'
pins={'certificate':(J/'native-empty-graph-composition-certificate.json','2650e9651c0bcc8dd9c0d7b21da73f990879cd5bdb505ddfd5546e6d086d0ad5'),'base':(H/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),'definitions':(H/'native-empty-p-domain-certificate.json','845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042')}
data={}
for k,(p,h) in pins.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h;data[k]=json.loads(p.read_text())
C=data['certificate'];Base=data['base'];Psrc=data['definitions'];assert C['templates'][:95]==Base['templates'] and C['terms'][:len(Base['terms'])]==Base['terms']
assert C['source_pin']==Base['source_pin'] and C['parent_certificate_sha256']==pins['base'][1]
ct=[];pool={};prior=H/'check-native-empty-union-p-witness-independent.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='a583b16f704dfec39ac14415902d21f08e16be50e6058094434c266cca17fb40'
keep={'mk','canon','i','q','r','neg','ex','And','Iff','D','All','free','sub','source_def','app'}
exec(compile(ast.Module(body=[n for n in ast.parse(prior.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in keep],type_ignores=[]),str(prior)+'-definitions','exec'))
cm=canon(C['terms']);pm=canon(Psrc['terms']);N=lambda n:mk('NUM',n);F=N(1)
NF=All(6,All(7,neg(app(31,6,7))));NH=All(6,All(7,neg(app(3,6,7))))
EY=ex(33,And(D(33),And(app(31,6,33),app(32,33,7))))
COMP=All(6,All(7,Iff(app(3,6,7),EY)))
OLD=All(7,neg(app(31,6,7)));NEW=All(33,neg(app(31,6,33)))
expected={'NoApp_f31':NF,'NoApp_h3':NH,'Compose_g32_f31_h3':COMP,'OldInnerF':OLD,'AlignedInnerF':NEW}
for k,a in expected.items():assert cm[C['definitions'][k]]==a,k
assert [s['name'] for s in C['templates'][95:]]==['emptyCompositionInnerBinderAlignmentFixed','emptyGraphsGiveCompositionFixed']
alpha,root=C['templates'][-2:];assert cm[alpha['output']]==i(OLD,NEW) and cm[root['output']]==i(NF,i(NH,COMP))
assert all(s['parameters']==s['guards']==[] for s in (alpha,root))
assert free(cm[alpha['output']])=={1,6,31} and free(cm[root['output']])=={1,3,31,32}
for s in (alpha,root):
 for a,b in s['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
 assert not any(rr['rule'] in ('CODE_ALIAS_R00','HYP','SUBST') for rr in s['proof'])
specs=[rr for rr in alpha['proof'] if rr['rule']=='CALL' and rr['args'][0]=='nativeSpecializationQuantifiedInputs']
assert specs and any([C['terms'][a][1] for a in rr['args'][1][:2]]==[7,33] for rr in specs)
assert any(rr['rule']=='CALL' and rr['args'][0]==alpha['name'] for rr in root['proof'])
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
done,sizes,depths,counts=replay(C);assert len(done)==97
negative=[]
for sn in (-2,-1):
 for j in range(len(C['templates'][sn]['disequalities'])):
  bad=copy.deepcopy(C);del bad['templates'][sn]['disequalities'][j]
  try:replay(bad)
  except (AssertionError,KeyError,IndexError,ValueError):negative.append('guard_%s_%02d'%(sn,j))
  else:raise AssertionError(('unneeded guard',sn,j))
for mode in ('omit_f_empty','omit_h_empty','different_h_result','reverse_alpha','wrong_middle_specialization','wrong_outer_GEN','open_HYP','self_CALL','forward_MP'):
 bad=copy.deepcopy(C);sa,sr=bad['templates'][-2:];ts=bad['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def t(k,*a):
  z=(k,*a)
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 if mode=='omit_f_empty':sr['output']=ts[sr['output']][2]
 elif mode=='omit_h_empty':sr['output']=t('I',C['definitions']['NoApp_f31'],C['definitions']['Compose_g32_f31_h3'])
 elif mode=='different_h_result':sr['output']=t('I',C['definitions']['NoApp_f31'],t('I',C['definitions']['NoApp_h3'],C['definitions']['NoApp_f31']))
 elif mode=='reverse_alpha':sa['output']=t('I',C['definitions']['AlignedInnerF'],C['definitions']['OldInnerF'])
 elif mode=='wrong_middle_specialization':next(rr for rr in sa['proof'] if rr['rule']=='CALL' and rr['args'][0]=='nativeSpecializationQuantifiedInputs')['args'][1][1]=t('NUM',7)
 elif mode=='wrong_outer_GEN':next(rr for rr in sr['proof'] if rr['rule']=='GEN' and ts[rr['args'][0]]==['NUM',6])['args'][0]=t('NUM',7)
 elif mode=='open_HYP':sr['proof'][0]['rule']='HYP'
 elif mode=='self_CALL':next(rr for rr in sr['proof'] if rr['rule']=='CALL')['args'][0]=sr['name']
 else:
  j=next(j for j,rr in enumerate(sr['proof']) if rr['rule']=='MP');sr['proof'][j]['args'][0]=j
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FIXED_LABEL_EMPTY_COMPOSITION_PASS','pins':{k:h for k,(p,h) in pins.items()},'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'preserved_parent_templates':95,'definitions_exact':list(expected),'roots':{s['name']:{'rows':len(s['proof']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'guards':[[C['terms'][a][1],C['terms'][b][1]] for a,b in s['disequalities']],'free_labels':sorted(free(cm[s['output']]))} for s in (alpha,root)},'new_row_rules':sorted({rr['rule'] for s in (alpha,root) for rr in s['proof']}),'negative_controls':negative,'scope':'Exact conditional fixed-label Compose from NoApp(f31) and NoApp(h3). No typed witness existence, hygienic-X0 identification, full X0, cardinal D/J or kernel theorem.'}
out=H/'native-empty-graph-composition-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
