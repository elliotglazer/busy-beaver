"""Independent exact union conversion audit, reusing accepted App source checks."""
from pathlib import Path
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent
seed=H/'check-native-c2-u-output-app-independent.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='9a196c43850668bbebda648c21134e2c77986de74bd75a0e522f5df6b57f21ba'
# Execute source-only checks from our independent App review, without its
# replay, mutations, or output. All input hashes and exact U occurrences remain checked.
body=[]
for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:
 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='rp'for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
PAPP=C;UP='75a117a822fecf5063d569d8852a543e7ec47168a6458a2f68cc5a814a790e5a';C=load(M/'native-actual-c2-u-union-certificate.json',UP)
assert len(C['templates'])==100 and C['templates'][:99]==PAPP['templates'] and C['terms'][:len(PAPP['terms'])]==PAPP['terms'] and C['source_pin']==PAPP['source_pin'] and C['parent_certificate_sha256']==CP
cm=canon(C['terms']);ci={x:j for j,x in enumerate(cm)}
a=op['Union']
for x,y in [(40,24),(42,26)]:a=substitute_free(a,x,y)
b=np['Union'];assert fv(a)==fv(b)=={1,22,24,26}and db(a)==db(b)
assert {k:cm[v]for k,v in C['definitions'].items()}=={'fixed_Union22_24_26':a,'actual_C2_Union13175':b}
NAME='fixedUnion22_24_26ToActualC2Union';r=C['templates'][-1]
assert r['name']==NAME and C['roots']==[NAME]and not r['parameters']and not r['guards']and cm[r['output']]==i(a,b)
assert len(r['proof'])==12527 and len(r['disequalities'])==115
for x,y in r['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1]
assert all(z['rule']in('CALL','MP','GEN','SYM','H1')for z in r['proof'])
calls=Counter(z['args'][0]for z in r['proof']if z['rule']=='CALL')
assert calls['fixedUOutputAppToActualC2UOutputApp']and calls['actualC2UOutputAppToFixedUOutputApp']
for z in r['proof']:
 if z['rule']=='CALL'and z['args'][0]in expected:assert z['args'][1]==[]
# Explicit matrix orientation and domain order, independent of producer align().
odx,j=allguard(a,6);ody,omatrix=allguard(j,7);ndx,j=allguard(b,28);ndy,nmatrix=allguard(j,29)
assert nmatrix==sm[13171]and ndx==sm[594]and ndy==sm[723]
lf,rf=conj(nmatrix);apt,disj=imp(lf);assert imp(rf)==(disj,apt);nr,aps=imp(disj);apr,f=imp(nr)
assert (apt,apr,aps,f)==(sm[9893],sm[9902],sm[9911],F)
assert fv(odx)=={1,6}and fv(ody)=={1,7}and fv(ndx)=={1,28}and fv(ndy)=={1,29}
# Strict original reader: no symbolic alias or new conversion rule.
rp=H/'check-native-library-q218.py';RDP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RDP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(C);assert len(done)==100 and not counts.get('CODE_ALIAS_R00',0)
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for k in(0,14,28,42,56,70,84,98,114):
 bad=copy.deepcopy(C);del bad['templates'][-1]['disequalities'][k];reject(bad,'missing_guard_'+str(k))
for mode in('reverse_endpoint','drop_old_union','GEN28_to29','GEN29_to28','reverse_App_forward','reverse_App_backward','invented_ALPHA','self_MP','drop_first_D','drop_second_D','AppR_to_AppS','AppT_to_AppR','reverse_OR_negation','omit_App_child_guard'):
 bad=copy.deepcopy(C);sc=bad['templates'][-1];ts=bad['terms'];ix={tuple(t):j for j,t in enumerate(ts)};d=bad['definitions']
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 def put(k):
  t=ct[k];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
 put=lru_cache(None)(put)
 if mode=='reverse_endpoint':sc['output']=term('I',d['actual_C2_Union13175'],d['fixed_Union22_24_26'])
 elif mode=='drop_old_union':sc['output']=d['actual_C2_Union13175']
 elif mode.startswith('GEN'):
  x,y=(28,29)if mode=='GEN28_to29'else(29,28);next(z for z in sc['proof']if z['rule']=='GEN'and ts[z['args'][0]]==['NUM',x])['args'][0]=ix['NUM',y]
 elif mode.startswith('reverse_App'):
  x,y=expected if mode=='reverse_App_forward'else expected[::-1];next(z for z in sc['proof']if z['rule']=='CALL'and z['args'][0]==x)['args'][0]=y
 elif mode=='invented_ALPHA':sc['proof'][0]['rule']='ALPHA'
 elif mode=='self_MP':
  j,z=next((j,z)for j,z in enumerate(sc['proof'])if z['rule']=='MP');z['args'][0]=j
 elif mode=='omit_App_child_guard':del bad['templates'][97]['disequalities'][0]
 else:
  if mode=='drop_first_D':target=q(28,q(29,i(ndy,nmatrix)))
  elif mode=='drop_second_D':target=q(28,i(ndx,q(29,nmatrix)))
  else:
   if mode=='AppR_to_AppS':matrix=Iff(apt,i(neg(aps),aps))
   elif mode=='AppT_to_AppR':matrix=Iff(apr,i(neg(apr),aps))
   else:matrix=Iff(apt,i(neg(aps),apr))
   target=q(28,i(ndx,q(29,i(ndy,matrix))))
  assert target!=b;sc['output']=term('I',d['fixed_Union22_24_26'],put(target));sc['proof'][sc['endpoint']]['formula']=sc['output']
 reject(bad,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C2_U_UNION_PASS','certificate_sha256':UP,'accepted_App_parent_sha256':CP,'source_sha256':SP,'old_witness_sha256':OP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RDP,'templates':len(done),'literal_parent_templates':99,'actual_union':13175,'old_union':12608,'formula_only_free_roles':[[40,24],[42,26]],'member_binders':[[6,7],[28,29]],'free_labels':[1,22,24,26],'root_rows':len(r['proof']),'root_guards':115,'App_calls':{x:calls[x]for x in expected},'rules':dict(Counter(z['rule']for z in r['proof'])),'tree_nodes':sizes[NAME],'tree_depth':depths[NAME],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact local forward Union conversion only; no surrounding S/T alpha, P/Well-domain conversions, U/C2/X0 closure or uniform compiler theorem.'}
assert report['seconds']<25
out=H/'native-c2-u-union-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
