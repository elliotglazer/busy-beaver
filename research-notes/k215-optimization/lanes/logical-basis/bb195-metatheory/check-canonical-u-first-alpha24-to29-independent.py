"""Independent lexical and native audit of first canonical-U outer Alpha24->29."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
p=H/'check-whole-u-specialization22-to27-supplier-independent.py'
SOURCE_READER='613c098a8855700ae346d65222e098b9c454f46f7e19e265d8a91e515275b8a7'
assert hashlib.sha256(p.read_bytes()).hexdigest()==SOURCE_READER
text=p.read_text(encoding='utf-8-sig');marker="\nEQ=mk('E',N(27),N(22));expected=";assert text.count(marker)==1
# Source parsing/substitution only. No producer is run, and Hprime is not
# assumed proved. Alpha is a closed comparison of its canonical consequent.
e={'__file__':str(p)};exec(compile(text.split(marker)[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];both=e['both'];ad=e['ad'];ex=e['ex'];fv=e['fv'];labs=e['labs'];it=e['it'];local=e['local'];sub=e['sub'];load=e['load'];unsafe=e['unsafe']
Hprime=e['B'];_,U=imp(Hprime);assert U==sub(e['nu'],22,27)and ts[U][:2]==('Q',N(24))
A=ts[U][2];first_captures=Counter(e['captures']);assert len(first_captures)==1
B=sub(A,24,29);V=Q(29,B);added=e['captures']-first_captures
assert len(added)==2 and sum(added.values())==2 and all(k[1:]==(24,29,29,4097)for k in added)
assert U==Q(24,A)and fv(U)==fv(V)=={1,27}and fv(A)=={1,24,27}and fv(B)=={1,27,29}
assert 29 in labs(A)and 29 not in fv(A)and 4097 in labs(U)and 4097 in labs(V)
raw=Q(29,unsafe(A,24,29));assert raw!=V
# The prior specialization's actual existential support4097 remains in place;
# new local4097 binders neither move nor replace that outer support witness.
def outer_witnesses(u,z):
 _,j=ad(u,z);_,j=ad(j,25);_,j=imp(j);_,j=imp(j)
 d26,j=both(ex(j,26));ds,body=both(ex(j,4097));return d26,ds,body
oldw=outer_witnesses(U,24);neww=outer_witnesses(V,29)
assert oldw[0]==neww[0]and oldw[1]==neww[1]and V!=it(e['X'],9325)
PINS={'transport':'d3d17c7748933f34cbed8756c28ce07b124c924495e6d7ccbfea932ec90d7180','target':'126466fdc51576f14951d80dab4b50b1366ce7986590e909c55c2046fbb5d78d','source':'b57aa4f1c00bbca6d3e83f67650fdca3250b5827a489b2400bae183fe141cb91','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
paths={k:E/('native-canonical-u-outer24-to29-'+k+'-certificate.json')for k in('transport','target','source')};paths['ops']=K/'native-neighborhood-probe-change-certificate.json'
parents={k:load(paths[k],pin)for k,pin in PINS.items()}
SPIN='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'
LINKPIN='1fcfc2ada557f5d56bec1204ce456082670a190e44a27f5f0119ec37d6952591'
C=load(E/'native-canonical-u-outer24-to29-linked-certificate.json',LINKPIN)
EQ=mk('E',N(29),N(24))
expected={'transport':I(EQ,I(A,B)),'target':I(B,Q(24,B)),'source':I(A,Q(29,A))}
exports={'transport':'canonicalUOuter24To29Transport','target':'canonicalUOuter24To29TargetVacuity','source':'canonicalUOuter24To29SourceVacuity'}
reader=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
done={};stats={}
defs={'OriginalSpecializedCanonicalU':U,'Outer29IntermediateU':V,'InputBody':A,'OutputBody':B}
for key,c in parents.items():
 assert time.monotonic()-START<25
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 if key!='ops':
  assert c['parent_certificate_sha256']==PINS['ops']and c['specialization_source_pin']==SPIN
  assert c['templates'][:97]==parents['ops']['templates']and c['terms'][:len(parents['ops']['terms'])]==parents['ops']['terms']and len(c['templates'])==98
  assert c['roots']==[exports[key]]and set(c['definitions'])==set(defs)
  assert {k:it(c,v)for k,v in c['definitions'].items()}==defs
  r=c['templates'][-1];assert not r['parameters']and not r['guards']and it(c,r['output'])==expected[key]
  assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
 d,sz,dp,cnt=replay(c);assert not cnt.get('CODE_ALIAS_R00',0);done[key]=d
 stats[key]={'sha256':PINS[key],'templates':len(d),'rows':sum(len(t['proof'])for t in c['templates'])}
def call(alias,name,args):
 s=done[alias][name];assert not s['guards']and len(args)==len(s['parameters']);binding=tuple(zip(s['parameters'],args))
 for x,y in s['disequalities']:
  a,b=ts[it(parents[alias],x,binding)],ts[it(parents[alias],y,binding)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
 return it(parents[alias],s['output'],binding)
required=[('transport',exports['transport'],()),('ops','exchange',(EQ,A,B)),('target',exports['target'],()),('ops','nativeSpecializationQuantifiedInputs',(N(24),N(29),A,B)),('source',exports['source'],()),('ops','nativeAlphaLiftQuantifiedInputs',(N(24),N(29),A,B))]
def check(c):
 assert c['format']=='exact-canonical-u-outer24-to29-linked-v1'and c['parent_pins']==PINS and c['specialization_source_sha256']==SPIN
 cm=local(c);assert set(c['definitions'])==set(defs)and{k:cm[v]for k,v in c['definitions'].items()}==defs
 out=[];calls=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert r['parent']in parents;args=tuple(cm[v]for v in r['args']);f=call(r['parent'],r['export'],args);calls.append((r['parent'],r['export'],args))
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;p,f=imp(out[a]);assert p==out[b]
  else:
   assert r['rule']=='GEN';v,a=r['args'];assert type(a)is int and 0<=a<j and ts[cm[v]][0]=='NUM';f=mk('Q',cm[v],out[a]);gens.append((j,ts[cm[v]][1]))
  assert f==cm[r['formula']];out.append(f)
 assert calls==required and gens==[(3,24),(5,24),(10,24),(11,29)]
 assert len(out)==15 and c['endpoint']==14 and out[-1]==cm[c['output']]==I(U,V)
 assert out[0]==expected['transport']and out[4]==expected['target']and out[9]==expected['source']
 assert out[2]==I(A,I(EQ,B))and out[8]==I(U,B)
 return out
out=check(C)
negative=[]
def put(c,j):
 tt=c['terms'];idx={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ts[v];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in idx:idx[z]=len(tt);tt.append(list(z))
  return idx[z]
 return go(j)
def wrong(c,j):c['output']=put(c,j);c['proof'][-1]['formula']=c['output']
def reject(name,edit):
 assert time.monotonic()-START<25
 c=copy.deepcopy(C);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
reject('capture-unsafe alpha target',lambda c:wrong(c,I(U,raw)))
reject('source without previous22-to27 capture',lambda c:wrong(c,I(e['nu'],V)))
reject('full H used instead of canonical U',lambda c:wrong(c,I(Hprime,V)))
reject('literal C1 U overclaim',lambda c:wrong(c,I(U,it(e['X'],9325))))
reject('reversed alpha',lambda c:wrong(c,I(V,U)))
reject('unconditional intermediate U',lambda c:wrong(c,V))
reject('unquantified target body',lambda c:wrong(c,I(U,B)))
reject('forged source-vacuity pin',lambda c:c['parent_pins'].__setitem__('source','0'*64))
reject('open transport hypothesis',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('wrong E orientation',lambda c:c['proof'][1]['args'].__setitem__(0,put(c,mk('E',N(24),N(29)))))
reject('source/target vacuity swap',lambda c:c['proof'][9].__setitem__('formula',put(c,expected['target'])))
for j in(3,5,10,11):reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(c,N(27))))
reject('wrong alpha parameter',lambda c:c['proof'][12]['args'].__setitem__(0,put(c,N(29))))
reject('self MP',lambda c:c['proof'][13]['args'].__setitem__(0,13))
reject('omitted target vacuity',lambda c:c['proof'][8]['args'].__setitem__(1,3))
for key in('transport','target','source'):
 original=parents[key]
 for mode in('guard_first','guard_middle','guard_last','HYP','self_MP','wrong_output'):
  assert time.monotonic()-START<25
  bad=copy.deepcopy(original);r=bad['templates'][-1]
  if mode.startswith('guard_'):
   idx={'guard_first':0,'guard_middle':len(r['disequalities'])//2,'guard_last':len(r['disequalities'])-1}[mode];r['disequalities'].pop(idx)
  elif mode=='HYP':r['proof'][0]['rule']='HYP'
  elif mode=='self_MP':
   j=next(j for j,s in enumerate(r['proof'])if s['rule']=='MP');r['proof'][j]['args'][0]=j
  else:r['output']=bad['definitions']['Outer29IntermediateU']
  try:replay(bad)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(key+':'+mode)
  else:raise AssertionError(('corrupt native parent accepted',key,mode))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_U_FIRST_ALPHA24_TO29_PASS','certificate_sha256':LINKPIN,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SOURCE_READER,'specialization_source_sha256':SPIN,'native_parents':stats,'prior_free_substitution_capture':[27,4097],'new_body_substitution':[24,29],'new_capture_events':[[k[3],k[4]]for k in added],'retained_existential_witnesses':[26,4097],'formula_free_labels':[1,27],'body_free_labels_before':[1,24,27],'body_free_labels_after':[1,27,29],'new_root_rows':{k:len(parents[k]['templates'][-1]['proof'])for k in exports},'new_root_guard_counts':{k:len(parents[k]['templates'][-1]['disequalities'])for k in exports},'linked_rows':15,'GEN_rows':[[3,24],[5,24],[10,24],[11,29]],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Closed forward Alpha between the exact free27-specialized canonical U and its first outer29 intermediate. Actual source/body capture, all finite input proofs and15 rows checked. No assumption that U is a theorem, no full-H application, no remaining inner-bound alignment to canonicalC1U9325 or kernel claim.'}
rawout=(json.dumps(report,indent=2)+'\n').encode();assert len(rawout)<3*1048576
with(H/'canonical-u-first-alpha24-to29-independent-check.json').open('xb')as f:f.write(rawout)
print(json.dumps(report,indent=2))

