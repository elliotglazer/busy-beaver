"""Whole-source reconstruction audit and bounded negative controls."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';OP='32968b6cfcc4972141ecd02636ae3c2d004b4a02dab300dca65abe5e38be700a';PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(H/'native-c2-whole-witness-coordinate-certificate.json',CP);O=load(W/'review/q218-u-integration/native-empty-source-typed-u-constant-map-certificate.json',OP);P=load(M/'native-r-only-library-q218.json',PP)
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
pairs=[(11,17),(12,20),(34,19),(3,22),(14,23)];sigma={a:b for p in pairs for a,b in (p,p[::-1])};GENERIC={s['name']:s for s in P['templates']}
def check(c):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==OP and c['coordinate_transpositions']==[list(p)for p in pairs]
 assert c['templates'][:95]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms'] and len(c['templates'])==140
 ts=c['terms'];pool={tuple(t):i for i,t in enumerate(ts)};assert len(pool)==len(ts)
 @lru_cache(None)
 def tr(j):
  t=O['terms'][j]
  if t[0]=='NUM':return pool['NUM',sigma.get(t[1],t[1])]
  if t[0]=='VAR':return pool[tuple(t)]
  return pool[t[0],tr(t[1]),tr(t[2])]
 assert all(tr(j)==j for j in range(len(P['terms'])))
 namemap={s['name']:(s['name']if s['name']in GENERIC else 'c2Coordinates_'+s['name'])for s in O['templates']}
 assert c['descendant_name_map']=={a:b for a,b in namemap.items()if a!=b}
 concrete=[s for s in O['templates']if s['name']not in GENERIC]
 assert len(concrete)==45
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
 antecedent,ex22=I(s['output']);body22=E(ex22,22);assert body22==c['definitions']['Constant_row_body'];D22,ex23=A(body22);body23=E(ex23,23);assert body23==c['definitions']['Constant_support_body'];oldbody,fung=A(body23);assert oldbody==c['definitions']['PUEmptyClass_support_body'];fun,graph=A(fung)
 assert antecedent==c['definitions']['EmptyClass_X11'] and fun==c['definitions']['Fun_h3_X11_Y12'] and graph==c['definitions']['Constant_h3_X11_y34']
 D23,rest=A(oldbody);well,rest=A(rest);p0,rest=A(rest);u0,rest=A(rest);cl,rest=A(rest);empty,noapp=A(rest)
 assert p0==c['definitions']['P_row3'] and u0==c['definitions']['U_row3'] and cl==c['definitions']['Class_row3'] and empty==c['definitions']['EmptyClass_row3'] and noapp==c['definitions']['NoApp_empty3']
 assert fv(s['output'])=={1,17,19,20} and fv(antecedent)=={1,17} and fv(fun)=={1,17,20,22} and fv(graph)=={1,17,19,22}
 # Verify the three source fields actually supplied by this witness match
 # the prior exact support-conversion antecedent, without assuming it.
 support=load(H/'native-actual-c2-witness-support-certificate.json','f33735e890391d347f4ab9faae0543f6b4ec95c1016e3a70e210a0e64a530c2d')
 @lru_cache(None)
 def sin(j):
  t=support['terms'][j];return pool[tuple(t)]if t[0]=='NUM'else pool[t[0],sin(t[1]),sin(t[2])]
 assert [D22,D23,well]==[sin(support['definitions'][k])for k in ('OldDomain22','OldDomain23','OldWell22_23')]
 guards=[]
 for a,b in s['disequalities']:
  assert ts[a][0]==ts[b][0]=='NUM' and type(ts[a][1])is int and type(ts[b][1])is int and ts[a][1]!=ts[b][1];guards.append([ts[a][1],ts[b][1]])
 assert len(guards)==226 and not(s['parameters']or s['guards'])
 done,sizes,depths,counts=replay(c)
 return {'templates':len(done),'terms':len(ts),'rebuilt_templates':45,'rebuilt_rows':sum(len(s['proof'])for s in concrete),'root':root,'root_rows':len(s['proof']),'root_guards':guards,'free_labels':sorted(fv(s['output'])),'actual_fields':{'antecedent':antecedent,'D22':D22,'D23':D23,'Well22_23':well,'P22':p0,'U22':u0,'Class22':cl,'EmptyClass22':empty,'NoApp22':noapp,'Fun22_X17_Y20':fun,'Constant22_X17_point19':graph},'support_conversion_antecedent_fields_match':True,'tree_nodes':sizes[root],'tree_depth':depths[root]}
result=check(C);negative=[]
for mode in ('wrong_external_map','move_false1','wrong_existential_output','drop_P_definition','drop_U_definition','leave_fixed_CALL','omit_CALL_witness_metadata','wrong_GEN','bad_alias','open_HYP','self_MP'):
 b=copy.deepcopy(C);ts=b['terms'];pool={tuple(t):i for i,t in enumerate(ts)};root=b['templates'][-1]
 if mode=='wrong_external_map':b['coordinate_transpositions'][0]=[11,18]
 elif mode=='move_false1':ts[pool['NUM',1]]=['NUM',2]
 elif mode=='wrong_existential_output':root['output']=b['definitions']['Constant_row_body']
 elif mode=='drop_P_definition':b['definitions']['P_row3']=b['definitions']['Class_row3']
 elif mode=='drop_U_definition':b['definitions']['U_row3']=b['definitions']['Class_row3']
 elif mode=='leave_fixed_CALL':
  row=next(r for s in b['templates'][95:]for r in s['proof']if r['rule']=='CALL' and r['args'][0].startswith('c2Coordinates_'));row['args'][0]=row['args'][0].removeprefix('c2Coordinates_')
 elif mode=='omit_CALL_witness_metadata':next(r for r in root['proof']if r['rule']=='CALL')['args'].pop()
 elif mode=='wrong_GEN':next(r for r in root['proof']if r['rule']=='GEN')['args'][0]=pool['NUM',20]
 elif mode=='bad_alias':next(r for s in b['templates'][95:]for r in s['proof']if r['rule']=='CODE_ALIAS_R00')['formula']=pool['NUM',0]
 elif mode=='open_HYP':root['proof'][0]['rule']='HYP'
 else:
  j,r=next((j,r)for j,r in enumerate(root['proof'])if r['rule']=='MP');r['args'][0]=j
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
for idx in (0,1,25,50,75,100,125,150,175,200,225):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][idx]
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('missing_guard_'+str(idx))
 else:raise AssertionError(idx)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'WHOLE_C2_WITNESS_RECONSTRUCTION_LOCAL_CHECKS_PASS','certificate_sha256':CP,'source_sha256':OP,'parent_sha256':PP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Actual supplied same Ex22/Ex23 witness at requested outer coordinates. Canonical antecedent and full hygienic P/U/graph conversion remain separate.'}
out=H/'native-c2-whole-witness-coordinate-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'templates':result['templates'],'new_rows':result['rebuilt_rows'],'fields':result['actual_fields'],'support_matches':result['support_conversion_antecedent_fields_match'],'negative_count':len(negative),'seconds':report['seconds']},indent=2))
