"""Independent exact-source forward output-PT P0 assembly audit; finite DAGs only."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';QDIR=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
REF='f70ae16d0d6a7718b494ad80f7d7493653570c5757392d3b57b4051bedb9ce5f'
p=QDIR/'review_deep_reverse_u_ps_gamma3.py';assert hashlib.sha256(p.read_bytes()).hexdigest()==REF
# Independent source parser only: no producer, replay, negative suite or writes.
e={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig').split('D=lambda')[0],str(p),'exec'),e)
ct=e['ts'];mk=e['mk'];I=e['I'];Q=e['Q'];R=e['R'];Num=e['N'];And=e['And'];im=e['im'];conj=e['both'];ex=e['ex'];allguard=e['ad'];fv=e['fv'];labs=e['labs'];safe=e['safe'];import_=e['import_'];X=e['X'];O=e['O']
XP=e['XP'];OP=e['WP'];F=Num(1)
MPIN='18f73dea0b77040a493975cbd65bfe4da887532d19ec3680bc35e196d3e82866'
CPIN='95caaf69ec93074dce81c641b835618d6330f1fcbfa9765981da9d02baba2970'
def load(p,pin):
 b=p.read_bytes();assert len(b)<=3*1048576 and hashlib.sha256(b).hexdigest()==pin
 return json.loads(b)
manifest=load(M/'forward-pt-p0-input-manifest.json',MPIN)
# Recover U from the complete C2 source rather than assigning P0 a convenient name.
j=import_(X,X['roots']['X0Constant_X17'])
for x in(19,20,21):_,j=allguard(j,x)
for _ in range(5):_,j=im(j)
_,j=conj(ex(j,22));_,j=conj(ex(j,23));_,j=conj(j);_,j=conj(j);actualU,_=conj(j)
assert actualU==import_(X,13199)
s=next(s for s in O['templates']if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
_,j=im(import_(O,s['output']));_,j=conj(ex(j,22));payload,_=conj(ex(j,23));_,j=conj(payload);_,j=conj(j);_,j=conj(j);oldU,_=conj(j)
assert oldU==import_(O,18676)
def uparts(j,labels):
 for z in labels[:2]:_,j=allguard(j,z)
 _,j=im(j);ps,j=im(j)
 for z in labels[2:]:_,j=conj(ex(j,z))
 _,j=conj(j);pt,_=conj(j)
 return ps,pt
def p0part(j,labels):
 for z in labels:_,j=allguard(j,z)
 _,j=im(j);_,j=im(j);return j
def split11(j):
 parts=[];suffixes=[j]
 for _ in range(10):a,j=conj(j);parts.append(a);suffixes.append(j)
 return parts+[j],suffixes
actualPS,actualPT=uparts(actualU,[24,25,26,27]);oldPS,_=uparts(oldU,[40,41,42,43])
assert actualPS==import_(X,12236) and actualPT==import_(X,13164) and oldPS==import_(O,7436)
np0=p0part(actualPS,[26,27]);tp0=p0part(actualPT,[28,29]);op0=p0part(oldPS,[17,20])
assert np0==import_(X,12230) and tp0==import_(X,13158) and op0==import_(O,7385)
@lru_cache(None)
def capture_safe(j,x,y):
 if x==y or x not in fv(j):return j,Counter()
 t=ct[j]
 if t[0]=='R':return R(*(y if ct[z][1]==x else ct[z][1]for z in t[1:])),Counter()
 if t[0]=='I':a,ac=capture_safe(t[1],x,y);b,bc=capture_safe(t[2],x,y);return I(a,b),ac+bc
 assert t[0]=='Q';z=ct[t[1]][1]
 if z==x:return j,Counter()
 if z!=y:b,c=capture_safe(t[2],x,y);return Q(z,b),c
 fresh=1+max({x,y}|set(labs(t[2])));a,ac=capture_safe(t[2],z,fresh);b,bc=capture_safe(a,x,y)
 return Q(fresh,b),ac+bc+Counter({(j,x,y,z,fresh):1})
# Reconstruct the forward output matrix independently of producer metadata.
common,captures=capture_safe(op0,17,28);np0=tp0
assert common==safe(op0,17,28) and safe(common,20,29)==common and fv(common)==fv(np0)=={1,28}
oldids=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355]
newids=[12452,12484,12655,12695,12722,12756,12822,12862,12966,13072,13128]
og,_=split11(op0);olds,oldrests=split11(common);news,newrests=split11(np0)
assert og==[import_(O,k)for k in oldids] and news==[import_(X,k)for k in newids]
assert olds==[capture_safe(g,17,28)[0]for g in og]
assert sum(captures.values())==1 and all(key[1:]==(17,28,28,101)for key in captures)
assert all(not capture_safe(g,17,28)[1]for k,g in enumerate(og)if k!=5)
assert ct[olds[5]][:2]==('Q',Num(101))
_,j=allguard(olds[10],24);_,j=allguard(j,25);_,j=im(j)
assert ct[j][:2]==('Q',Num(26))
GPIN='3a06c75b109767a782b67ae21cff3c6938cdbda604215270699230d2c36eca5c'
gates=load(M/'forward-pt-p0-independent-gates.json',GPIN)
assert gates['status']=='ALL_FINAL_CLAUSE_SOURCE_REVIEWS_PASS' and gates['unresolved']==[]
for k in(8,9,10):
 gate=gates['clauses'][str(k)];assert gate['accepted'] is True and gate['certificate_sha256']==manifest['clauses'][k]['sha256']
 for evidence in gate['evidence']:assert hashlib.sha256((W/evidence['path']).read_bytes()).hexdigest()==evidence['sha256']
# Distinct PRA source acceptance is the review of my Gamma9 production.
assert gates['clauses']['9']['evidence'][0]['sha256']=='f21eaa11756fdbfbdbceba4f2ef20f4dff6201cfff84f3b00d3142dc8a3d9100'
# Strict exact-native replay once per parent hash, not proof receipts.
rp=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay']
cache={};parentstats=[]
def native(pin,path=None):
 if pin in cache:return cache[pin]
 assert time.monotonic()-START<25
 path=W/(path or manifest['native_parent_paths'][pin]);c=load(path,pin)
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00')for s in c['templates']for r in s['proof'])
 done,_,_,_=replay(c);assert len(done)==len(c['templates'])
 cache[pin]=(c,done);parentstats.append({'sha256':pin,'path':str(path.relative_to(W)),'templates':len(done),'rows':sum(len(s['proof'])for s in c['templates'])})
 return cache[pin]
@lru_cache(None)
def call(pin,name,args):
 c,done=native(pin);s=done[name];assert len(args)==len(s['parameters']) and not s['guards']
 bind=tuple(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  x,y=ct[import_(c,a,bind)],ct[import_(c,b,bind)];assert x[0]==y[0]=='NUM' and x[1]!=y[1]
 return import_(c,s['output'],bind)
def local(c):
 out=[]
 for j,t in enumerate(c['terms']):
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;out.append(Num(t[1]))
  else:assert len(t)==3 and t[0]in('I','Q','R','E')and all(type(v)is int and 0<=v<j for v in t[1:]);out.append(mk(t[0],out[t[1]],out[t[2]]))
 return out
def child_link(c,expected):
 cm=local(c);ds=[]
 assert all(p in manifest['native_parent_paths']for p in c['parent_pins'].values())
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=call(c['parent_pins'][r['parent']],r['export'],tuple(cm[v]for v in r['args']))
  elif r['rule']=='MP':a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;p,f=im(ds[a]);assert p==ds[b]
  else:assert r['rule']=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j and ct[cm[v]][0]=='NUM';f=mk('Q',cm[v],ds[p])
  assert f==cm[r['formula']];ds.append(f)
 assert c['endpoint']==len(ds)-1 and ds[-1]==cm[c['output']]==expected
 return ds[-1]
children=[];childstats=[];childpackets={}
assert len(manifest['clauses'])==11
for k,item in enumerate(manifest['clauses']):
 assert item['index']==k
 expected=I(olds[k],news[k]);pin=item['sha256']
 if item['native_export']is None:
  c=load(W/item['path'],pin);childpackets[k]=c
  for p in c['parent_pins'].values():native(p)
  result=child_link(c,expected);childstats.append({'index':k,'sha256':pin,'link_rows':len(c['proof'])})
 else:
  c,done=native(pin,item['path']);result=call(pin,item['native_export'],());assert result==expected
  childstats.append({'index':k,'sha256':pin,'native_export':item['native_export']})
 children.append(result)
ops=manifest['ops_sha256'];native(ops)
expectedpins={f'gamma{k}':{'path':x['path'],'certificate_sha256':x['sha256'],'native_export':x['native_export']}for k,x in enumerate(manifest['clauses'])};expectedpins['ops']={'certificate_sha256':ops}
C=load(M/'native-u-output-pt-p0-forward-linked-certificate.json',CPIN)
def assembly(c):
 assert c['format']=='forward-output-pt-p0-eleven-conjunct-linked-v1' and c['parent_pins']==expectedpins and c['input_manifest_sha256']==MPIN and c['independent_gate_file_sha256']==GPIN
 assert c['source_pins']=={'whole_witness':OP,'full_x0':XP} and c['source_terms']=={'raw_old_p':7457,'paid_old_pt':1214,'old_p0':7385,'actual_p':13164,'actual_p0':13158}
 cm=local(c);d=c['definitions'];assert set(d)=={'ActualP0','OldCaptureSafeP0','actual_clauses','old_clauses'}
 assert cm[d['ActualP0']]==np0 and cm[d['OldCaptureSafeP0']]==common
 assert [cm[v]for v in d['actual_clauses']]==news and [cm[v]for v in d['old_clauses']]==olds
 ds=[];imports=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_GAMMA':k=r['index'];assert type(k)is int and 0<=k<11 and set(r)=={'rule','index','formula'};f=children[k];imports.append(k)
  elif r['rule']=='CALL':assert r['parent']=='ops';f=call(ops,r['export'],tuple(cm[v]for v in r['args']))
  else:assert r['rule']=='MP';a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;p,f=im(ds[a]);assert p==ds[b]
  assert f==cm[r['formula']];ds.append(f)
 assert imports==list(range(11)) and len(ds)==102 and c['endpoint']==101 and ds[-1]==cm[c['output']]==I(common,np0)
 assert len(c['conjunction_steps'])==10
 for step,k in zip(c['conjunction_steps'],reversed(range(10))):
  assert step['index']==k and step['row']==20+9*(9-k)
  assert cm[step['actual_suffix']]==newrests[k] and cm[step['old_suffix']]==oldrests[k]
  assert ds[step['row']]==I(oldrests[k],newrests[k])
 return ds[-1]
assembly(C)
negative=[]
def reject(name,mut):
 assert time.monotonic()-START<25
 c=copy.deepcopy(C);mut(c)
 try:assembly(c)
 except(AssertionError,IndexError,KeyError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
def put(c,j):
 ts=c['terms'];ix={tuple(t):k for k,t in enumerate(ts)}
 @lru_cache(None)
 def add(v):
  t=ct[v];z=t if t[0]=='NUM'else(t[0],add(t[1]),add(t[2]))
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 return add(j)
def wrong(c,f):c['output']=put(c,f);c['proof'][-1]['formula']=c['output']
reject('Gamma10_replaced_by9',lambda c:c['proof'][11].__setitem__('index',9))
reject('missing_Gamma10',lambda c:c['proof'].pop(11))
reject('forged_child_pin',lambda c:c['parent_pins']['gamma10'].__setitem__('certificate_sha256','0'*64))
reject('unproved_import',lambda c:c['proof'][1].__setitem__('rule','HYP'))
reject('cyclic_import',lambda c:c['proof'][1].__setitem__('args',[101]))
reject('import_out_of_range',lambda c:c['proof'][1].__setitem__('index',11))
reject('self_MP',lambda c:c['proof'][13]['args'].__setitem__(0,13))
reject('wrong_final_premise',lambda c:c['proof'][-1]['args'].__setitem__(1,1))
reject('reversed_association_metadata',lambda c:c['conjunction_steps'].reverse())
reject('shallow_output',lambda c:wrong(c,I(common,import_(X,11484))))
reject('input_PS_output',lambda c:wrong(c,I(common,import_(X,12230))))
reject('unsubstituted_old_body',lambda c:wrong(c,I(op0,np0)))
reject('whole_PT_overclaim',lambda c:wrong(c,I(oldPS,actualPT)))
reject('reversed_direction',lambda c:wrong(c,I(np0,common)))
reject('dropped_input',lambda c:wrong(c,np0))
# Reject an actual malformed Gamma10 proof before it could supply an import.
bad=copy.deepcopy(childpackets[10]);bad['proof'][-1]['args'][1]=0
try:child_link(bad,I(olds[10],news[10]))
except(AssertionError,IndexError,KeyError,TypeError,ValueError):negative.append('actual_Gamma10_child_corruption')
else:raise AssertionError('corrupt child accepted')
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FORWARD_OUTPUT_PT_P0_ASSEMBLY_PASS','reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'certificate_sha256':CPIN,'input_manifest_sha256':MPIN,'source_reader_sha256':REF,'native_reader_sha256':RP,'source_full_X0_sha256':XP,'source_witness_sha256':OP,'actual_PT_P0':[13164,13158],'old_PT_P0':[7457,7385],'old_clause_ids':oldids,'actual_clause_ids':newids,'whole_substitution':[17,28],'capture':[28,101],'capture_occurrences':1,'Gamma10_outer_binder_preserved':24,'output_free_labels':[1,28],'native_parent_count':len(parentstats),'native_parents':parentstats,'child_checks':childstats,'child_link_rows':sum(x.get('link_rows',0)for x in childstats),'assembly_rows':102,'conjunction_maps':10,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact whole capture-safe S(oldP0_7385,17,28) implies actual output PT P0_13158, via fully replayed finite child proofs. Assembly-only review; distinct PRA acceptance supplies Gamma9 source review. No outer PT/U, shallow P, full C2, internal resource or Lean/MM0 kernel claim.'}
assert report['seconds']<25
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'forward-output-pt-p0-assembly-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k!='native_parents'},indent=2))
