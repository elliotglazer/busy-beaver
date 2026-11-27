"""Independent exact U closure and actual P/U witness consumption review."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;R=H.parents[2];E=R/'lanes/equality-seed/full-q-n-calculus';I=R/'review/q218-u-integration'
pins={'final':(I/'native-empty-p-u-domain-certificate.json','0c49267cd2c5deaf6035cbbe401f41c68029a63381106523a6d110e41f532694'),'closure':(I/'native-empty-u-closure-certificate.json','5114e7bef230e121ed28748bb9eb5a1143d62e1438260f4f69d2f0eda8b208c2'),'union':(E/'native-empty-union-p-witness-certificate.json','0f6f000fb40060638627d75e5e5f35b8c838ce16a6e99d61cfa5428041639828'),'P':(H/'native-empty-p-domain-certificate.json','845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042')}
data={}
for key,(p,h) in pins.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h;data[key]=json.loads(p.read_text())
C=data['final'];Close=data['closure'];Uparent=data['union'];Psrc=data['P']
ct=[];pool={};prior=H/'check-native-empty-union-p-witness-independent.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='a583b16f704dfec39ac14415902d21f08e16be50e6058094434c266cca17fb40'
keep={'mk','canon','i','q','r','neg','ex','And','Iff','D','All','free','sub','source_def','app','well','PPfun','union','normalize_schema'}
exec(compile(ast.Module(body=[n for n in ast.parse(prior.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in keep],type_ignores=[]),str(prior)+'-pure-functions','exec'))
cm=canon(C['terms']);lm=canon(Close['terms']);um=canon(Uparent['terms']);pm=canon(Psrc['terms']);N=lambda n:mk('NUM',n);F=N(1);p0=source_def('P0_bound11')
NA=All(6,All(7,neg(app(3,6,7))))
T=ex(42,And(D(42),ex(43,And(D(43),And(well(42,43),And(PPfun(42),union(42)))))))
U=All(40,All(41,i(well(40,41),i(PPfun(40),T))))
P3=PPfun(3);Inner=And(D(14),And(well(3,14),And(P3,And(U,NA))));Row=And(D(3),ex(14,Inner));Actual=ex(3,Row)
UN='emptyInitialRelationHasUFixed';AN='emptySupportedPURelationExistsFixed';Uroot=next(s for s in C['templates'] if s['name']==UN);Aroot=next(s for s in C['templates'] if s['name']==AN)
assert cm[Uroot['output']]==i(NA,U) and cm[Aroot['output']]==Actual
assert not Uroot['parameters'] and not Uroot['guards'] and not Aroot['parameters'] and not Aroot['guards']
assert cm[C['definitions']['U_row3']]==U and cm[C['definitions']['P_row3']]==P3
assert cm[C['definitions']['PU_support_body']]==Inner and cm[C['definitions']['PU_row_body']]==Row
assert lm[Close['definitions']['U_row3']]==U
assert free(U)=={1,3} and free(Actual)=={1}
assert C['source_pin']==Close['source_pin']==Uparent['source_pin']==Psrc['source_pin']
assert C['parent_certificate_sha256']==pins['closure'][1] and C['p_witness_parent_sha256']==pins['P'][1]
assert Close['parent_certificate_sha256']==pins['union'][1]
# Unchanged parent proofs, including the same P0 binder identities.
up={s['name']:s for s in Uparent['templates']};lp={s['name']:s for s in Close['templates']};pp={s['name']:s for s in Psrc['templates']}
assert len(Close['templates'])==len(Uparent['templates'])+1
for s in Close['templates']:
 if s['name']!=UN:assert normalize_schema(s,lm)==normalize_schema(up[s['name']],um)
for s in C['templates']:
 if s['name']==AN:continue
 if s['name'] in lp:assert normalize_schema(s,cm)==normalize_schema(lp[s['name']],lm)
 else:assert normalize_schema(s,cm)==normalize_schema(pp[s['name']],pm)
# Both actual suppliers are visibly consumed, not inserted as hypotheses.
suppliers=[rr for rr in Aroot['proof'] if rr['rule']=='CALL' and rr['args'][0] in (UN,'emptySupportedPRelationExistsFixed')]
assert sorted(rr['args'][0] for rr in suppliers)==sorted([UN,'emptySupportedPRelationExistsFixed'])
assert any(rr['rule']=='GEN' and C['terms'][rr['args'][0]]==['NUM',3] for rr in Aroot['proof'])
assert any(rr['rule']=='GEN' and C['terms'][rr['args'][0]]==['NUM',14] for rr in Aroot['proof'])
assert any(rr['rule']=='GEN' and C['terms'][rr['args'][0]]==['NUM',40] for rr in Uroot['proof'])
assert any(rr['rule']=='GEN' and C['terms'][rr['args'][0]]==['NUM',41] for rr in Uroot['proof'])
# Independently established native checker; no producer runs or numeric expansion.
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['check']
cd,cs,ctdepth,cc=replay(Close);done,sizes,depths,counts=replay(C)
assert len(done)==116
for root in (Uroot,Aroot):assert all(C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1] for a,b in root['disequalities'])
negative=[]
for name,idx in [(UN,0),(UN,37),(UN,74),(AN,0),(AN,112),(AN,225)]:
 bad=copy.deepcopy(C);root=next(s for s in bad['templates'] if s['name']==name);del root['disequalities'][idx]
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(name+':guard'+str(idx))
 else:raise AssertionError((name,idx))
for mode in ('wrong_universal40','wrong_universal41','wrong_existential3','wrong_existential14','wrong_P_supplier','wrong_U_supplier','open_HYP','wrong_final_output'):
 bad=copy.deepcopy(C);look={s['name']:s for s in bad['templates']};uu=look[UN];aa=look[AN]
 if mode.startswith('wrong_universal'):
  old=int(mode[len('wrong_universal'):]);new=41 if old==40 else 40
  row=next(rr for rr in uu['proof'] if rr['rule']=='GEN' and bad['terms'][rr['args'][0]]==['NUM',old]);row['args'][0]=bad['terms'].index(['NUM',new])
 elif mode.startswith('wrong_existential'):
  old=int(mode[len('wrong_existential'):]);new=14 if old==3 else 3
  row=next(rr for rr in aa['proof'] if rr['rule']=='GEN' and bad['terms'][rr['args'][0]]==['NUM',old]);row['args'][0]=bad['terms'].index(['NUM',new])
 elif mode=='wrong_P_supplier':next(rr for rr in aa['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptySupportedPRelationExistsFixed')['args'][0]='emptyInitialRelationHasPFixed'
 elif mode=='wrong_U_supplier':next(rr for rr in aa['proof'] if rr['rule']=='CALL' and rr['args'][0]==UN)['args'][0]='emptyInitialRelationHasPFixed'
 elif mode=='open_HYP':aa['proof'][0]['rule']='HYP'
 else:aa['output']=C['definitions']['PU_row_body']
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EXACT_U_CLOSURE_AND_ACTUAL_PU_WITNESS_PASS','pins':{k:h for k,(p,h) in pins.items()},'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'closure_templates':len(cd),'U_free_labels':sorted(free(U)),'actual_free_labels':sorted(free(Actual)),'roots':{n:{'rows':len(done[n]['proof']),'guards':len(done[n]['disequalities']),'tree_nodes':sizes[n],'tree_depth':depths[n]} for n in (UN,AN)},'negative_controls':negative,'scope':'Full source-defined U property and an actual initial supported empty P/U witness, not cardinal D/J/Zero or kernel closure.'}
out=H/'native-empty-p-u-domain-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
