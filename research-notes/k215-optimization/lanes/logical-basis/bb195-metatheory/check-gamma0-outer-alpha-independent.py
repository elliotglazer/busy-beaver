"""Independent exact four-binder Gamma0 alpha review."""
from pathlib import Path
import ast,hashlib,copy,json,time
H=Path(__file__).resolve().parent;seed=H/'check-gamma0-shared-app-independent.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='1f7f211d29bdc9971e1f078cfb54e0f85a45f2db488cda7c979299d642bc8b38'
# Reuse only independently reconstructed full source occurrences.
body=[]
for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:
 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='a'for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
CP='e5e0045fbab70e715dec771cb6f9c11e5865ee695d8cae7d46d1e56c7b5e0330';C=load(E/'native-c2-gamma0-outer-alpha-certificate.json',CP);cm=canon(C['terms'])
assert len(C['templates'])==98 and C['templates'][:97]==P['templates']and C['terms'][:len(P['terms'])]==P['terms']and C['source_pin']==P['source_pin']
a=substitute_free(og,17,24);changes=Counter();ren={12:26,21:27,22:28,23:29}
@lru_cache(None)
def move(j):
 t=ct[j]
 if t[0]in('NUM','R'):return j
 if t[0]=='I':return mk('I',move(t[1]),move(t[2]))
 assert t[0]=='Q';x=ct[t[1]][1];body=t[2];y=ren.get(x,x)
 if y!=x:
  assert y not in fv(body)-{x};changes[x]+=1;body=substitute_free(body,x,y)
 return q(y,move(body))
b=move(a);assert changes==Counter({12:1,21:1,22:1,23:1})and fv(a)==fv(b)=={1,24}and db(a)==db(b)and b!=ng
assert {k:cm[v]for k,v in C['definitions'].items()}=={'OldAlignedP0Gamma0':a,'OuterRenamedGamma0':b}
assert C['old_gamma0_source_term']==6617 and C['old_p0_source_term']==7385 and C['actual_p_source_term']==11490 and C['ultimate_actual_gamma0_source_term']==10767 and C['actual_c2_p0_source_term']==11484
NAME='oldAlignedGamma0ToOuterRenamedGamma0';sc=C['templates'][-1];assert C['roots']==[NAME]and sc['name']==NAME and not sc['parameters']and not sc['guards']and cm[sc['output']]==i(a,b)
assert len(sc['proof'])==6594 and len(sc['disequalities'])==100
for x,y in sc['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1]
parts=filterparts(b,[26,27,28,29,6,7]);assert fv(parts['Filter'])=={1,24,26,28}
# The retained old App layout still binds5 internally; actual App binds32.
def app_pair(j):
 nq,f=imp(j);assert f==F;assert ct[nq][0]=='Q';return ct[ct[nq][1]][1]
assert app_pair(parts['AppT'])==5 and app_pair(nparts['AppT'])==32
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(C);assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for k in(0,10,20,30,40,50,60,70,80,90,99):
 d=copy.deepcopy(C);del d['templates'][-1]['disequalities'][k];reject(d,'missing_guard_'+str(k))
for mode in('reverse_endpoint','claim_actual_Gamma0','drop_source','GEN26_to12','GEN27_to21','GEN28_to22','GEN29_to23','invented_ALPHA','selfMP','bad_alpha_parameter'):
 d=copy.deepcopy(C);r=d['templates'][-1];ts=d['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def put(j):
  t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
 if mode=='reverse_endpoint':r['output']=term('I',d['definitions']['OuterRenamedGamma0'],d['definitions']['OldAlignedP0Gamma0'])
 elif mode=='claim_actual_Gamma0':r['output']=term('I',d['definitions']['OldAlignedP0Gamma0'],put(ng));r['proof'][r['endpoint']]['formula']=r['output']
 elif mode=='drop_source':r['output']=d['definitions']['OuterRenamedGamma0']
 elif mode.startswith('GEN'):
  x,y=map(int,mode[3:].split('_to'));next(z for z in r['proof']if z['rule']=='GEN'and ts[z['args'][0]]==['NUM',x])['args'][0]=term('NUM',y)
 elif mode=='invented_ALPHA':r['proof'][0]['rule']='ALPHA'
 elif mode=='selfMP':
  j,z=next((j,z)for j,z in enumerate(r['proof'])if z['rule']=='MP');z['args'][0]=j
 else:next(z for z in r['proof']if z['rule']=='CALL'and z['args'][0]=='nativeAlphaLiftQuantifiedInputs')['args'][1][0]=term('NUM',1)
 reject(d,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_GAMMA0_OUTER_ALPHA_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'templates':len(done),'literal_parent_templates':97,'old_Gamma0':6617,'ultimate_Gamma0':10767,'source_role_alignment':[17,24],'paid_binder_map':ren,'unchanged_inner_member_binders':[6,7],'unchanged_old_App_pair_binder':5,'root_rows':6594,'root_guards':100,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Paid four outer binder changes only. Full old inner body retained. Actual inner definitions and complete Gamma0/P/U remain separate.'}
assert report['seconds']<25
out=H/'gamma0-outer-alpha-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
