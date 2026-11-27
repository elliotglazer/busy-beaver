"""Independent exact C1 Total input: existential and uniqueness scopes."""
from pathlib import Path
import ast,hashlib,copy,json,time
H=Path(__file__).resolve().parent;seed=H/'check-c1-canonical-range-input-independent.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='4c0c4787b6baa4e1f5f06820d2872996950d3de1144369eb727daa6334a0b13c'
# Only source reconstruction of the actual enclosing C1 Fun premises.
body=[]
for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:
 if isinstance(st,ast.Assert)and 'fv(nr)'in ast.unparse(st.test):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
CP='9118b4d8a643da3204074138ebf374fecf5905c54b903317f2e6a8d35e4a10ec';C=load(K/'native-c1-canonical-total-input-certificate.json',CP);cm=canon(C['terms'])
assert len(C['templates'])==98 and C['templates'][:97]==P['templates']and C['terms'][:len(P['terms'])]==P['terms']and C['source_pin']==P['source_pin']
assert(nt,ot)==(sm[8255],om[34016])and fv(nt)==fv(ot)=={1,17,23}and 19 not in fv(nt)and 19 not in fv(ot)and db(nt)==db(ot)
assert {k:cm[v]for k,v in C['definitions'].items()}=={'CanonicalC1Total23X17Y19':nt,'OldCompositionTotal23X17Y19':ot}
Iff=lambda a,b:And(i(a,b),i(b,a))
def Nb(x,y,p):return And(q(p,Iff(R(x,p),R(y,p))),q(p,Iff(R(p,x),R(p,y))))
def total_parts(j,x,y,z,probe):
 dx,j=allguard(j,x);source,ex=imp(j);dy,j=conj(exists(ex,y));appxy,uniq=conj(j);dz,uniqueBody=allguard(uniq,z);appxz,eq=imp(uniqueBody)
 assert eq==Nb(z,y,probe)
 assert fv(dx)=={1,x}and fv(dy)=={1,y}and fv(dz)=={1,z}
 assert fv(source)=={1,17,x}and fv(appxy)=={1,23,x,y}and fv(appxz)=={1,23,x,z}
 def app_role(k,row,coords):
  nq,f=imp(k);assert f==F and ct[nq][0]=='Q';p=ct[ct[nq][1]][1];raw,f=imp(ct[nq][2]);assert f==F;d,raw=conj(raw);mem,pair=conj(raw)
  assert mem==R(row,p)and fv(d)=={1,p}and fv(pair)==set([1,p,*coords])
 app_role(source,17,[x]);app_role(appxy,23,[x,y]);app_role(appxz,23,[x,z])
 return{'Dx':dx,'SourceClass':source,'Existential':ex,'Dy':dy,'Appxy':appxy,'Uniqueness':uniq,'Dz':dz,'UniqueBody':uniqueBody,'Appxz':appxz,'Equality':eq}
np=total_parts(nt,27,28,29,4096);op=total_parts(ot,6,7,13,100)
NAME='canonicalC1Total23X17Y19ToOldCompositionTotal';sc=C['templates'][-1];assert C['roots']==[NAME]and sc['name']==NAME and not sc['parameters']and not sc['guards']and cm[sc['output']]==i(nt,ot)
assert len(sc['proof'])==24976 and len(sc['disequalities'])==158
for x,y in sc['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1]
assert all(r['rule']in('CALL','MP','GEN','SYM','H1')for r in sc['proof'])
# Preserve the pinned prose-only source-ID correction, not a certificate rewrite.
er=K/'native-c1-total-source-id-metadata-erratum.txt';EP='9f7088da9fb3e6b7eec787688e3cd39b08508b2dfd79f329da3b9b0eb8ce19d1';assert hashlib.sha256(er.read_bytes()).hexdigest()==EP
assert 'Total8142' in C['meaning']and'8255'in er.read_text()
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
for g in(0,17,34,51,68,85,102,119,136,157):
 bad=copy.deepcopy(C);del bad['templates'][-1]['disequalities'][g];reject(bad,'missing_guard_'+str(g))
for mode in('reverse_endpoint','drop_source','claim_Fun','GEN28_wrong','GEN29_wrong','bad_alpha_actual','invented_ALPHA','selfMP','reverse_probe','drop_old_Dy','drop_old_Dz','drop_uniqueness','half_neighborhood','wrong_unique_reference'):
 bad=copy.deepcopy(C);r=bad['templates'][-1];ts=bad['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def put(j):
  t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
 if mode=='reverse_endpoint':r['output']=term('I',put(ot),put(nt))
 elif mode=='drop_source':r['output']=put(ot)
 elif mode=='claim_Fun':r['output']=term('I',put(cf),put(of));r['proof'][r['endpoint']]['formula']=r['output']
 elif mode.startswith('GEN'):
  x=28 if mode=='GEN28_wrong'else 29
  next(z for z in r['proof']if z['rule']=='GEN'and ts[z['args'][0]]==['NUM',x])['args'][0]=term('NUM',17)
 elif mode=='bad_alpha_actual':next(z for z in r['proof']if z['rule']=='CALL'and z['args'][0]=='nativeAlphaLiftQuantifiedInputs')['args'][1][0]=term('NUM',1)
 elif mode=='invented_ALPHA':r['proof'][0]['rule']='ALPHA'
 elif mode=='selfMP':
  j,z=next((j,z)for j,z in enumerate(r['proof'])if z['rule']=='MP');z['args'][0]=j
 elif mode=='reverse_probe':
  z=next(z for z in r['proof']if z['rule']=='CALL'and z['args'][0]in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'));z['args'][0]='neighborhoodProbe4096To100'if z['args'][0]=='neighborhoodProbe100To4096'else'neighborhoodProbe100To4096'
 else:
  if mode=='drop_old_Dy':inner=And(op['Appxy'],op['Uniqueness'])
  else:
   if mode=='drop_old_Dz':uniq=q(13,op['UniqueBody'])
   elif mode=='drop_uniqueness':uniq=None
   elif mode=='half_neighborhood':uniq=q(13,i(op['Dz'],i(op['Appxz'],conj(op['Equality'])[0])))
   else:uniq=q(13,i(op['Dz'],i(op['Appxz'],Nb(13,6,100))))
   inner=And(op['Dy'],op['Appxy']if uniq is None else And(op['Appxy'],uniq))
  wrong=q(6,i(op['Dx'],i(op['SourceClass'],neg(q(7,neg(inner))))));assert wrong!=ot
  r['output']=term('I',put(nt),put(wrong));r['proof'][r['endpoint']]['formula']=r['output']
 reject(bad,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_CANONICAL_TOTAL_INPUT_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'metadata_erratum_sha256':EP,'templates':len(done),'literal_parent_templates':97,'canonical_Fun_Total':[8258,8255],'old_actual_Fun_Total':[34019,34016],'free_labels':[1,17,23],'binders':{'canonical':[27,28,29,4096],'old':[6,7,13,100]},'root_rows':24976,'root_guards':158,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact canonical Total to old input Total, preserving all D, existence and full Nb uniqueness. Fun link/C1 normalization and closure remain separate.'}
assert report['seconds']<25
out=H/'c1-canonical-total-input-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

