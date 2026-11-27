"""Independent full C1 P0 finite assembly review; no producer generators."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
REFPIN='86418e591cea54a709a076fcb83529b735514b968e0d04342b4c0e9ac7359a01';p=OWN/'review_c1_p_outer_and_guards.py';assert hashlib.sha256(p.read_bytes()).hexdigest()==REFPIN
# Independently authored source extraction only, stopping before proof checks/writes.
e={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig').split('# Independently rebuild old/canonical Well')[0],str(p),'exec'),e)
ct=e['ts'];oldmk=e['mk']
def mk(*t):
 assert len(ct)<50000;return oldmk(*t)
e['mk']=mk
I=e['I'];Q=e['Q'];R=e['R'];Num=e['N'];F=e['F'];And=e['And'];im=e['arr'];conj=e['both'];ex=e['ex'];allguard=e['allD'];fv=e['fv'];labs=e['labs'];safe=e['safe']
O=e['O'];X=e['X'];A=e['C']['outer'];oldP=e['original'];canonicalP=e['canonical'];common=e['op'];np0=e['np']
XP=e['spec']['x0'][1];OP=e['spec']['witness'][1];AP=e['spec']['outer'][1]
MPIN='19bedf7837dee06669142982a5fa8cce25c0a91c18d77991a549cbfb502aa9a9';CPIN='b744c9a9d35923bee7956b65527300a46096715f3daa39fe20e35d29d705fd3f'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
def import_(c,j,bind=()):
 binding=dict(bind)
 @lru_cache(None)
 def go(i):
  assert type(i)is int and 0<=i<len(c['terms'])
  if i in binding:return binding[i]
  t=c['terms'][i]
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;return mk(*t)
  assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(k)is int and 0<=k<i for k in t[1:]);return mk(t[0],go(t[1]),go(t[2]))
 return go(j)
manifest=load(E/'c1-forward-p0-input-manifest.json',MPIN)
assert manifest['source']=={'C1_witness':OP,'full_X0':XP,'paid_P_outer':AP,'intake':'f4dfe070e8505674f417903643e68635bbe8fc614b711ec4b99171002bb8b5a5'}
_,j=conj(import_(X,X['roots']['X0_X17']));c1,_=conj(j);assert c1==import_(X,9457)==import_(X,X['roots']['X0Composition_X17'])
op0=import_(O,7385);assert common==safe(op0,17,29)==import_(A,9149)and np0==import_(X,7073)and safe(common,21,30)==common
assert fv(common)==fv(np0)=={1,29}and e['captures']==[(29,101,17,29)]
def split11(j):
 parts=[];suffixes=[j]
 for _ in range(10):a,j=conj(j);parts.append(a);suffixes.append(j)
 return parts+[j],suffixes
alignedids=[8764,8795,8831,8867,8893,8949,8980,9011,9047,9083,9119];newids=[6141,6173,6431,6471,6498,6532,6598,6664,6881,6987,7043]
og,_=split11(op0);olds,oldrests=split11(common);news,newrests=split11(np0)
assert olds==[import_(A,k)for k in alignedids]and news==[import_(X,k)for k in newids]and olds==[safe(g,17,29)for g in og]
assert ct[og[5]][:2]==ct[olds[5]][:2]==('Q',Num(14));_,a=allguard(og[5],14);_,b=allguard(olds[5],14);assert ct[a][:2]==('Q',Num(29))and ct[b][:2]==('Q',Num(101))
reviewpins=[]
for k,item in enumerate(manifest['clauses']):
 assert item['index']==k and item['old_aligned_id']==alignedids[k]and item['canonical_id']==newids[k]
 gate=item['independent_review'];raw=(W/gate['path']).read_bytes();assert hashlib.sha256(raw).hexdigest()==gate['sha256'];reviewpins.append(gate)
 if k==10:
  r=json.loads(raw);assert gate['sha256']=='300339d6a9b407d8ea7edae77b54e7a033210549010b2b1ec5a98d1ed92c6243'and r['verdict']=='PASS'and r['certificate_sha256']==item['sha256']and not r['source_review_conditions']and not r['required_corrections']
  assert r['shared_edge_source_text_sha256']==manifest['clauses'][9]['independent_review']['sha256']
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
 assert len(c['terms'])<50000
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
C=load(E/'native-c1-p0-forward-linked-certificate.json',CPIN)
def assembly(c):
 assert c['format']=='c1-forward-p0-eleven-conjunct-linked-v1'and c['parent_pins']==expectedpins and c['input_manifest_sha256']==MPIN
 assert c['source_pins']==manifest['source']and c['source_terms']=={'original_C1_P0':7385,'aligned_C1_P0':9149,'canonical_C1_P0':7073}
 assert c['whole_substitution']==[17,29]and c['capture']=={'Gamma_index':5,'bound_label':29,'fresh_label':101}
 cm=local(c);d=c['definitions'];assert set(d)=={'C1AlignedP0','CanonicalC1P0','old_clauses','canonical_clauses'}
 assert cm[d['C1AlignedP0']]==common and cm[d['CanonicalC1P0']]==np0 and [cm[v]for v in d['old_clauses']]==olds and [cm[v]for v in d['canonical_clauses']]==news
 ds=[];imports=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_GAMMA':k=r['index'];assert type(k)is int and 0<=k<11 and set(r)=={'rule','index','formula'};f=children[k];imports.append(k)
  elif r['rule']=='CALL':assert r['parent']=='ops';f=call(ops,r['export'],tuple(cm[v]for v in r['args']))
  else:assert r['rule']=='MP';a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;p,f=im(ds[a]);assert p==ds[b]
  assert f==cm[r['formula']];ds.append(f)
 assert imports==list(range(11))and len(ds)==102 and c['endpoint']==101 and ds[-1]==cm[c['output']]==I(common,np0)
 assert len(c['conjunction_steps'])==10
 for step,k in zip(c['conjunction_steps'],reversed(range(10))):
  assert step['index']==k and step['row']==20+9*(9-k)
  assert cm[step['old_suffix']]==oldrests[k]and cm[step['canonical_suffix']]==newrests[k]and ds[step['row']]==I(oldrests[k],newrests[k])
 return ds[-1]
assembly(C);negative=[]
def reject(name,mut):
 assert time.monotonic()-START<25;c=copy.deepcopy(C);mut(c)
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
reject('missing_Gamma5',lambda c:c['proof'].pop(6))
reject('forged_child_pin',lambda c:c['parent_pins']['gamma10'].__setitem__('certificate_sha256','0'*64))
reject('unproved_import',lambda c:c['proof'][1].__setitem__('rule','HYP'))
reject('cyclic_import',lambda c:c['proof'][1].__setitem__('args',[101]))
reject('import_out_of_range',lambda c:c['proof'][1].__setitem__('index',11))
reject('self_MP',lambda c:c['proof'][13]['args'].__setitem__(0,13))
reject('wrong_final_premise',lambda c:c['proof'][-1]['args'].__setitem__(1,1))
reject('reversed_association_metadata',lambda c:c['conjunction_steps'].reverse())
reject('PT_output',lambda c:wrong(c,I(common,import_(X,13158))))
reject('shallow_C2_output',lambda c:wrong(c,I(common,import_(X,11484))))
O2=load(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad');c2common=safe(import_(O2,7385),17,29);assert c2common!=common
reject('wrong_C2_witness_same_ID7385',lambda c:wrong(c,I(c2common,np0)))
reject('unsubstituted_old_body',lambda c:wrong(c,I(op0,np0)))
reject('whole_P_overclaim',lambda c:wrong(c,I(oldP,canonicalP)))
reject('reversed_direction',lambda c:wrong(c,I(np0,common)))
reject('dropped_input',lambda c:wrong(c,np0))
reject('lost_Gamma5_capture',lambda c:c['capture'].__setitem__('fresh_label',29))
reject('capture_assigned_to_Gamma10',lambda c:c['capture'].__setitem__('Gamma_index',10))
for k in(5,10):
 bad=copy.deepcopy(childpackets[k]);assert bad['proof'][-1]['rule']=='MP';bad['proof'][-1]['args'][1]=1 if bad['proof'][-1]['args'][1]==0 else 0
 try:child_link(bad,I(olds[k],news[k]))
 except(AssertionError,IndexError,KeyError,TypeError,ValueError):negative.append('actual_child_corruption_'+str(k))
 else:raise AssertionError('corrupt child accepted')
assert len(cache)==29 and time.monotonic()-START<25 and len(ct)<50000
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_COMPLETE_C1_P0_ASSEMBLY_PASS','reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'certificate_sha256':CPIN,'input_manifest_sha256':MPIN,'source_reader_sha256':REFPIN,'native_reader_sha256':RP,'source_witness':OP,'source_X0':XP,'paid_outer_source':AP,'source_clause_ids':alignedids,'canonical_clause_ids':newids,'whole_substitution':[17,29],'capture':[29,101],'capture_clause':5,'output_free_labels':[1,29],'native_parent_count':len(parentstats),'native_parents':parentstats,'child_checks':childstats,'child_link_rows':sum(x.get('link_rows',0)for x in childstats),'assembly_rows':102,'conjunction_maps':10,'source_review_gates':reviewpins,'remaining_source_conditions':[],'negative_controls':negative,'seconds':time.monotonic()-START,'syntax_terms':len(ct),'scope':'Exact C1 whole capture-safe P0_9149 implies canonical P0_7073 via eleven real finite child derivations and native conjunction maps. Whole P, C1/U/X0, numerical resource bounds and kernel endpoints remain separate.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'c1-p0-assembly-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('native_parents','source_review_gates')},indent=2))
