"""Whole-source reconstruction audit and bounded negative controls."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';OP='e9215ffe5323431d63b80a01915a2b6bc904a9f2ac8994e7d7a7feba66756bca';PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(H/'native-c1-whole-witness-coordinate-certificate.json',CP);O=load(W/'review/q218-u-integration/native-empty-source-typed-u-composition-certificate.json',OP);P=load(M/'native-r-only-library-q218.json',PP)
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
pairs=[(11,17),(34,19),(12,21),(31,23),(32,25),(3,27),(14,28)];sigma={a:b for p in pairs for a,b in (p,p[::-1])};GENERIC={s['name']:s for s in P['templates']}
def check(c):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==OP and c['coordinate_transpositions']==[list(p)for p in pairs]
 assert c['templates'][:95]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms'] and len(c['templates'])==144
 ts=c['terms'];pool={tuple(t):i for i,t in enumerate(ts)};assert len(pool)==len(ts)
 @lru_cache(None)
 def tr(j):
  t=O['terms'][j]
  if t[0]=='NUM':return pool['NUM',sigma.get(t[1],t[1])]
  if t[0]=='VAR':return pool[tuple(t)]
  return pool[t[0],tr(t[1]),tr(t[2])]
 assert all(tr(j)==j for j in range(len(P['terms'])))
 namemap={s['name']:(s['name']if s['name']in GENERIC else 'c1Coordinates_'+s['name'])for s in O['templates']}
 assert c['descendant_name_map']=={a:b for a,b in namemap.items()if a!=b}
 concrete=[s for s in O['templates']if s['name']not in GENERIC]
 assert len(concrete)==49
 for s,new in zip(concrete,c['templates'][95:]):
  assert new['name']==namemap[s['name']] and new['parameters']==[tr(j)for j in s['parameters']]
  assert new['guards']==[[tr(j)for j in g]for g in s['guards']] and new['disequalities']==[[tr(j)for j in g]for g in s['disequalities']]
  assert new['output']==tr(s['output']) and new['endpoint']==s['endpoint'] and len(new['proof'])==len(s['proof'])
  for a,b in zip(s['proof'],new['proof']):
   kind=a['rule'];args=a['args'];assert b['rule']==kind and b['formula']==tr(a['formula'])
   if kind=='CALL':want=[namemap[args[0]],[tr(j)for j in args[1]],args[2]]
   elif kind=='GEN':want=[tr(args[0]),args[1]]
   elif kind in ('MP','CODE_ALIAS_R00'):want=args
   elif kind=='R8':want=[*[tr(j)for j in args[:4]],args[4]]
   else:want=[tr(j)for j in args]
   assert b['args']==want
 assert c['definitions']=={k:tr(j)for k,j in O['definitions'].items()}
 root=namemap[O['roots'][0]];assert c['roots']==[root];s=c['templates'][-1];assert s['name']==root
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='I':return fv(t[1])|fv(t[2])
  if t[0]=='R':return frozenset(ts[k][1]for k in t[1:])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 F=pool['NUM',1]
 def I(j):assert ts[j][0]=='I';return ts[j][1:]
 def A(j):
  m,f=I(j);assert f==F;a,nb=I(m);b,f=I(nb);assert f==F;return a,b
 def E(j,z):
  q,f=I(j);assert f==F;t=ts[q];assert t[0]=='Q' and ts[t[1]]==['NUM',z];body,f=I(t[2]);assert f==F;return body
 antecedent,ex27=I(s['output']);body27=E(ex27,27);assert body27==c['definitions']['Composition_row_body'];D27,ex28=A(body27);body28=E(ex28,28);assert body28==c['definitions']['Composition_support_body'];oldbody,fg=A(body28);assert oldbody==c['definitions']['PUEmptyClass_support_body'];fun,graph=A(fg)
 assert antecedent==c['definitions']['SourcePremise'] and fun==c['definitions']['Fun_h3_X11_Z12'] and graph==c['definitions']['Compose_g32_f31_h3']
 ec,funf=A(antecedent);assert ec==c['definitions']['EmptyClass_X11'] and funf==c['definitions']['Fun_f31_X11_Y34']
 D28,rest=A(oldbody);well,rest=A(rest);p0,rest=A(rest);u0,rest=A(rest);cl,rest=A(rest);empty,noapp=A(rest)
 assert p0==c['definitions']['P_row3'] and u0==c['definitions']['U_row3'] and cl==c['definitions']['Class_row3'] and empty==c['definitions']['EmptyClass_row3'] and noapp==c['definitions']['NoApp_empty3']
 assert fv(s['output'])=={1,17,19,21,23,25} and fv(antecedent)=={1,17,19,23} and fv(fun)=={1,17,21,27} and fv(graph)=={1,23,25,27}
 # Exact canonical C1 scope, extracted independently from the frozen whole X0.
 X=load(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f');xt=X['terms'];xf=next(i for i,z in enumerate(xt)if z==['NUM',1])
 def xi(i):assert xt[i][0]=='I';return xt[i][1:]
 def xa(i):
  m,f=xi(i);assert f==xf;a,nb=xi(m);b,f=xi(nb);assert f==xf;return a,b
 def xe(i,z):
  q,f=xi(i);assert f==xf and xt[q][0]=='Q'and xt[xt[q][1]]==['NUM',z];b,f=xi(xt[q][2]);assert f==xf;return b
 j=X['roots']['X0Composition_X17'];scope={}
 for name,z,isclass in [('Y',19,True),('Z',21,True),('f',23,False),('g',25,False)]:
  for label in (z,z+1):
   q=xt[j];assert q[0]=='Q'and xt[q[1]]==['NUM',label];scope[name+'D'+str(label)],j=xi(q[2])
  for field in (['Well','P','U','Class']if isclass else ['Well','P','U']):scope[name+field],j=xi(j)
 function_pair,actual_goal=xi(j);actual_funf,actual_fung=xa(function_pair);ad27,ex28=xa(xe(actual_goal,27));ad28,rest=xa(xe(ex28,28));awell,rest=xa(rest);ap,rest=xa(rest);au,rest=xa(rest);afun,acomp=xa(rest)
 actual={'inputFun_f_X_Y':actual_funf,'inputFun_g_Y_Z':actual_fung,'output':actual_goal,'D27':ad27,'D28':ad28,'Well27_28':awell,'P27':ap,'U27':au,'Fun_h_X_Z':afun,'Compose_g_f_h':acomp}
 assert actual=={'inputFun_f_X_Y':8258,'inputFun_g_Y_Z':8317,'output':9426,'D27':589,'D28':594,'Well27_28':2210,'P27':7079,'U27':9325,'Fun_h_X_Z':9385,'Compose_g_f_h':9402}
 guards=[]
 for a,b in s['disequalities']:
  assert ts[a][0]==ts[b][0]=='NUM' and type(ts[a][1])is int and type(ts[b][1])is int and ts[a][1]!=ts[b][1];guards.append([ts[a][1],ts[b][1]])
 assert len(guards)==247 and not(s['parameters']or s['guards'])
 done,sizes,depths,counts=replay(c)
 return {'templates':len(done),'terms':len(ts),'rebuilt_templates':49,'rebuilt_rows':sum(len(s['proof'])for s in concrete),'root':root,'root_rows':len(s['proof']),'root_guards':guards,'free_labels':sorted(fv(s['output'])),'actual_fields':{'antecedent':antecedent,'EmptyClass17_old':ec,'InputFun23_X17_Y19_old':funf,'D27_old':D27,'D28_old':D28,'Well27_28_old':well,'P27_old':p0,'U27_old':u0,'Class27_old':cl,'EmptyClass27_old':empty,'NoApp27_old':noapp,'Fun27_X17_Z21_old':fun,'Compose25_23_27_old':graph},'canonical_C1_scope':scope,'canonical_C1_fields':actual,'tree_nodes':sizes[root],'tree_depth':depths[root]}
result=check(C);negative=[]
for mode in ('wrong_external_map','move_false1','wrong_existential_output','drop_P_definition','drop_U_definition','leave_fixed_CALL','omit_CALL_witness_metadata','wrong_GEN','bad_alias','open_HYP','self_MP'):
 b=copy.deepcopy(C);ts=b['terms'];pool={tuple(t):i for i,t in enumerate(ts)};root=b['templates'][-1]
 if mode=='wrong_external_map':b['coordinate_transpositions'][0]=[11,18]
 elif mode=='move_false1':ts[pool['NUM',1]]=['NUM',2]
 elif mode=='wrong_existential_output':root['output']=b['definitions']['Composition_row_body']
 elif mode=='drop_P_definition':b['definitions']['P_row3']=b['definitions']['Class_row3']
 elif mode=='drop_U_definition':b['definitions']['U_row3']=b['definitions']['Class_row3']
 elif mode=='leave_fixed_CALL':
  row=next(r for s in b['templates'][95:]for r in s['proof']if r['rule']=='CALL' and r['args'][0].startswith('c1Coordinates_'));row['args'][0]=row['args'][0].removeprefix('c1Coordinates_')
 elif mode=='omit_CALL_witness_metadata':next(r for r in root['proof']if r['rule']=='CALL')['args'].pop()
 elif mode=='wrong_GEN':next(r for r in root['proof']if r['rule']=='GEN')['args'][0]=pool['NUM',20]
 elif mode=='bad_alias':next(r for s in b['templates'][95:]for r in s['proof']if r['rule']=='CODE_ALIAS_R00')['formula']=pool['NUM',0]
 elif mode=='open_HYP':root['proof'][0]['rule']='HYP'
 else:
  j,r=next((j,r)for j,r in enumerate(root['proof'])if r['rule']=='MP');r['args'][0]=j
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
for idx in (0,1,25,50,75,100,125,150,175,200,246):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][idx]
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('missing_guard_'+str(idx))
 else:raise AssertionError(idx)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'WHOLE_C1_WITNESS_RECONSTRUCTION_LOCAL_CHECKS_PASS','certificate_sha256':CP,'source_sha256':OP,'parent_sha256':PP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Actual supplied same Ex27/Ex28 witness at requested outer coordinates. Canonical antecedent and full hygienic P/U/graph conversion remain separate.'}
out=H/'native-c1-whole-witness-coordinate-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'templates':result['templates'],'new_rows':result['rebuilt_rows'],'fields':result['actual_fields'],'canonical_C1':result['canonical_C1_fields'],'negative_count':len(negative),'seconds':report['seconds']},indent=2))
