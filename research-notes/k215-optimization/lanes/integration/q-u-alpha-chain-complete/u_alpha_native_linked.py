"""Fixed-whitelist actual native/linked validator for the four outer-U alpha transports."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import ast,hashlib,json,time
W=Path(__file__).resolve().parents[3]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';QM=W/'lanes/q-machine/viable-alternative'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ROOT_PATH='lanes/integration/q-u-alpha-chain-complete/native-u-alpha-chain-complete-linked-certificate.json'
LEGACY={'1fcfc2ada557f5d56bec1204ce456082670a190e44a27f5f0119ec37d6952591': {'path': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-outer24-to29-linked-certificate.json', 'format': 'exact-canonical-u-outer24-to29-linked-v1', 'parents': {'transport': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-outer24-to29-transport-certificate.json', 'target': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-outer24-to29-target-certificate.json', 'source': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-outer24-to29-source-certificate.json', 'ops': 'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'}, 'pins': {'transport': 'd3d17c7748933f34cbed8756c28ce07b124c924495e6d7ccbfea932ec90d7180', 'target': '126466fdc51576f14951d80dab4b50b1366ce7986590e909c55c2046fbb5d78d', 'source': 'b57aa4f1c00bbca6d3e83f67650fdca3250b5827a489b2400bae183fe141cb91', 'ops': '65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}, 'selector': {'endpoint': 14, 'output': 4191}}, 'a653e27d06afca389297f96bb0c46c82e137c77011590fc69530612f8c4a0b39': {'path': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-support25-to30-linked-certificate.json', 'format': 'exact-canonical-u-support25-to30-linked-v1', 'parents': {'transport': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-support25-to30-transport-certificate.json', 'target': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-support25-to30-target-certificate.json', 'source': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-support25-to30-source-certificate.json', 'ops': 'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'}, 'pins': {'transport': 'ad6afe5f68d68c1ceb5b908566fd0a3ea686f5ce77738204213b9f1a91359eee', 'target': 'e5869d297597c68e5872e9cf914be2364a711d5ae3a5b2a68009ac4ec3841ae3', 'source': 'e29684087f24398e6200675f13e628557d1be35e46f459286ead10ea0a2d76c5', 'ops': '65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}, 'selector': {'endpoint': 21, 'output': 2946}}, '234f572a69a89c2bd389bbc6c64834cfdd6dfbc5119cb3b8098a46778118a1f5': {'path': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-exist26-to31-linked-certificate.json', 'format': 'exact-canonical-u-exist26-to31-linked-v1', 'parents': {'transport': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-exist26-to31-transport-certificate.json', 'target': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-exist26-to31-target-certificate.json', 'source': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-exist26-to31-source-certificate.json', 'ops': 'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'}, 'pins': {'transport': '40d8cd97e4c7b5ecd02ecda15a55a95d48bc31f7bd30a3b27dc176618cab916c', 'target': '23db739f31a1683ab3715ec5097cd95ea592fbb428ed445ba39e0cbba11d2be3', 'source': 'f103510308f3db18f39440adaf65f5195ef6ca87dab3dcc8a58fd68edc587898', 'ops': '65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}, 'selector': {'endpoint': 38, 'output': 3103}}, 'ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7': {'path': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-existsupport4097-to32-linked-certificate.json', 'format': 'exact-canonical-u-existsupport4097-to32-linked-v1', 'parents': {'transport': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-existsupport4097-to32-transport-certificate.json', 'target': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-existsupport4097-to32-target-certificate.json', 'source': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-existsupport4097-to32-source-certificate.json', 'ops': 'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'}, 'pins': {'transport': 'b615f55e2e932e23e2e19fac656129e572ae13c1ca5e98d354b74492f07441d6', 'target': '91d6aec1465a5f13c2c68340d722a4cf059b8cdd42bbdb27b4e646dc2e1c1b12', 'source': 'd5f13835cac7e34b473e957f9bef68557ff1067f1037d03974c21c35c71125b9', 'ops': '65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}, 'selector': {'endpoint': 53, 'output': 3197}}}
NATIVE={'d3d17c7748933f34cbed8756c28ce07b124c924495e6d7ccbfea932ec90d7180': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-outer24-to29-transport-certificate.json', '126466fdc51576f14951d80dab4b50b1366ce7986590e909c55c2046fbb5d78d': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-outer24-to29-target-certificate.json', 'b57aa4f1c00bbca6d3e83f67650fdca3250b5827a489b2400bae183fe141cb91': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-outer24-to29-source-certificate.json', '65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c': 'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json', 'ad6afe5f68d68c1ceb5b908566fd0a3ea686f5ce77738204213b9f1a91359eee': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-support25-to30-transport-certificate.json', 'e5869d297597c68e5872e9cf914be2364a711d5ae3a5b2a68009ac4ec3841ae3': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-support25-to30-target-certificate.json', 'e29684087f24398e6200675f13e628557d1be35e46f459286ead10ea0a2d76c5': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-support25-to30-source-certificate.json', '40d8cd97e4c7b5ecd02ecda15a55a95d48bc31f7bd30a3b27dc176618cab916c': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-exist26-to31-transport-certificate.json', '23db739f31a1683ab3715ec5097cd95ea592fbb428ed445ba39e0cbba11d2be3': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-exist26-to31-target-certificate.json', 'f103510308f3db18f39440adaf65f5195ef6ca87dab3dcc8a58fd68edc587898': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-exist26-to31-source-certificate.json', 'b615f55e2e932e23e2e19fac656129e572ae13c1ca5e98d354b74492f07441d6': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-existsupport4097-to32-transport-certificate.json', '91d6aec1465a5f13c2c68340d722a4cf059b8cdd42bbdb27b4e646dc2e1c1b12': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-existsupport4097-to32-target-certificate.json', 'd5f13835cac7e34b473e957f9bef68557ff1067f1037d03974c21c35c71125b9': 'lanes/equality-seed/full-q-n-calculus/native-canonical-u-existsupport4097-to32-source-certificate.json'}
def legacy_files(pin,c):
 assert pin in LEGACY;spec=LEGACY[pin]
 assert c['format']==spec['format']and c['parent_pins']==spec['pins']
 assert c['endpoint']==spec['selector']['endpoint']and c['output']==spec['selector']['output']
 assert 'export'not in c and 'parent_files'not in c
 return spec['parents']
def source_context():
 seen={}
 def load(p,pin=None):
  raw=p.read_bytes();assert len(raw)<3*1048576;actual=hashlib.sha256(raw).hexdigest();assert pin is None or actual==pin
  c=json.loads(raw);assert len(c.get('terms',[]))<50000
  seen[str(p.relative_to(W)).replace('\\','/')]={'sha256':actual,'bytes':len(raw),'terms':len(c.get('terms',[]))};return c
 def record(p,pin=None):
  raw=p.read_bytes();actual=hashlib.sha256(raw).hexdigest();assert len(raw)<3*1048576 and(pin is None or actual==pin)
  seen[str(p.relative_to(W)).replace('\\','/')]={'sha256':actual,'bytes':len(raw)};return raw.decode('utf-8-sig')
 X=load(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
 O=load(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
 Hproof=load(K/'native-whole-c2-u-forward-linked-certificate.json','2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf')
 Spec=load(E/'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6')
 ts=[];pool={}
 def mk(*t):
  if t not in pool:assert len(ts)<50000;pool[t]=len(ts);ts.append(t)
  return pool[t]
 N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda n,b:mk('Q',N(n),b);F=N(1)
 NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda n,b:NEG(Q(n,NEG(b)))
 def read(c,root):
  @lru_cache(None)
  def go(j):
   t=c['terms'][j];assert t[0]in('NUM','I','Q','R','E')
   if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;return N(t[1])
   assert len(t)==3 and all(type(x)is int and 0<=x<j for x in t[1:]);return mk(t[0],go(t[1]),go(t[2]))
  return go(root)
 def imp(j):assert ts[j][0]=='I';return ts[j][1:]
 def both(j):
  a,f=imp(j);assert f==F;a,b=imp(a);b,f=imp(b);assert f==F;return a,b
 def ad(j,n):assert ts[j][:2]==('Q',N(n));return imp(ts[j][2])
 def ex(j,n):
  q,f=imp(j);assert f==F and ts[q][:2]==('Q',N(n));b,f=imp(ts[q][2]);assert f==F;return b
 @lru_cache(None)
 def free(j):
  t=ts[j]
  if t[0]=='NUM':assert j==F;return frozenset()
  if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
  if t[0]=='I':return free(t[1])|free(t[2])
  return free(t[2])-{ts[t[1]][1]}
 @lru_cache(None)
 def labels(j):
  t=ts[j]
  if t[0]=='NUM':return frozenset()
  if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
  if t[0]=='I':return labels(t[1])|labels(t[2])
  return labels(t[2])|{ts[t[1]][1]}
 captures=[]
 @lru_cache(None)
 def sub(j,a,b):
  if a==b or a not in free(j):return j
  t=ts[j]
  if t[0]in('R','E'):return mk(t[0],*[N(b if ts[v][1]==a else ts[v][1])for v in t[1:]])
  if t[0]=='I':return I(sub(t[1],a,b),sub(t[2],a,b))
  assert t[0]=='Q';v=ts[t[1]][1];body=t[2]
  if v==b:
   fresh=max(labels(body)|{a,b})+1;captures.append([a,b,v,fresh]);body=sub(body,v,fresh);v=fresh
  return Q(v,sub(body,a,b))
 # Recover canonical C2 U from the complete original X0, not a producer field label.
 j=read(X,X['roots']['X0Constant_X17'])
 for z in(19,20,21):_,j=ad(j,z)
 for _ in range(5):_,j=imp(j)
 _,j=both(ex(j,22));_,j=both(ex(j,23));_,j=both(j);_,j=both(j);nu,_=both(j)
 assert nu==read(X,13199)and nu!=read(X,9325)
 sc=next(t for t in O['templates']if t['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
 _,j=imp(read(O,sc['output']));_,j=both(ex(j,22));payload,_=both(ex(j,23));_,j=both(payload);_,j=both(j);_,j=both(j);ou,_=both(j)
 assert ou==read(O,18676)
 H=I(ou,nu);assert H==read(Hproof,Hproof['output'])and free(H)=={1,22}
 H27=sub(H,22,27);assert read(Spec,Spec['output'])==I(Q(22,H),H27)
 assert captures==[[22,27,27,4097]]
 old27,U0=imp(H27);assert U0==sub(nu,22,27)and free(U0)=={1,27}
 # Reconstruct each selected lexical change and its complete surrounding context.
 cap0=len(captures);assert ts[U0][:2]==('Q',N(24));a0=ts[U0][2];b0=sub(a0,24,29);U1=Q(29,b0)
 assert captures[cap0:]==[[24,29,29,4097],[24,29,29,4097]]
 dr,support25=ad(U1,29);assert ts[support25][:2]==('Q',N(25));a1=ts[support25][2]
 cap1=len(captures);b1=sub(a1,25,30);U2=Q(29,I(dr,Q(30,b1)));assert len(captures)==cap1
 _,j=ad(U2,29);ds,j=ad(j,30);wi,j=imp(j);pi,oldex=imp(j);payload=ex(oldex,26);a2=NEG(payload)
 cap2=len(captures);b2=sub(a2,26,31);newex=NEG(Q(31,b2));U3=Q(29,I(dr,Q(30,I(ds,I(wi,I(pi,newex))))))
 assert captures[cap2:]==[[26,31,31,4097]]
 chain_captures=list(captures);assert sub(b2,31,26)!=a2
 inverse_probe_captures=captures[len(chain_captures):];captures[:]=chain_captures
 _,j=ad(U3,29);_,j=ad(j,30);_,j=imp(j);_,j=imp(j);graph=ex(j,31);dg,supp=both(graph);payload=ex(supp,4097);a3=NEG(payload)
 cap3=len(captures);b3=sub(a3,4097,32);new_supp=NEG(Q(32,b3));graph_new=EX(31,AND(dg,new_supp));U4=Q(29,I(dr,Q(30,I(ds,I(wi,I(pi,graph_new))))))
 assert len(captures)==cap3
 chain=[U0,U1,U2,U3,U4];assert all(free(u)=={1,27}for u in chain)
 canonical=read(X,9325);assert U4!=canonical
 
 fields=load(E/'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148')
 def uf(j):
  row,j=ad(j,29);support,j=ad(j,30);well,j=imp(j);pp,j=imp(j);dgraph,j=both(ex(j,31));dsupport,j=both(ex(j,32));wo,j=both(j);po,union=both(j);return[row,support,well,pp,dgraph,dsupport,wo,po,union]
 assert uf(U4)==[read(fields,j)for j in fields['definitions']['old_fields']]
 SOURCE={
  'checker':(M/'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
  'native_reader':(E/'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
  'native_base':(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
  'source_audit':(K/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29')}
 for p,pin in SOURCE.values():record(p,pin)
 def load_dag(c):
  out=[]
  for j,t in enumerate(c['terms']):
   assert t[0]in('NUM','I','Q','R','E')
   if t[0]=='NUM':out.append(mk(*t))
   else:
    assert len(t)==3 and all(type(x)is int and 0<=x<j for x in t[1:]);out.append(mk(t[0],out[t[1]],out[t[2]]))
  return out
 unpack=imp
 return locals()

class Engine:
 def __init__(self,ctx,start=None,limit=18):
  self.g=ctx;self.start=start if start is not None else time.monotonic();self.limit=limit
  self.cache={};self.active=set();self.files={};self.metrics={};self.guard_checks=0;self.instances={};self.rows=Counter()
  checker=ctx['SOURCE']['checker'][0];body=[]
  for st in ast.parse(checker.read_text()).body:
   if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
   body.append(st)
  env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env)
  self.native_replay=env['ns']['replay']
 def cap(self):assert time.monotonic()-self.start<self.limit,'bounded verification time cap'
 def read(self,path,pin):
  path=(W/path).resolve();assert path.is_relative_to(W.resolve());raw=path.read_bytes()
  assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  c=json.loads(raw);assert len(c['terms'])<50000
  self.files.setdefault(pin,{'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(c['terms'])})
  return c
 def prove(self,path,pin):
  self.cap()
  if pin in self.cache:
   actual=str((W/path).resolve().relative_to(W.resolve())).replace('\\','/')
   if actual!=self.files[pin]['path']:self.read(path,pin)
   return self.cache[pin]
  assert pin not in self.active,'circular certificate';self.active.add(pin)
  c=self.read(path,pin);tick=time.monotonic()
  if 'templates'in c:
   assert pin in NATIVE and str((W/path).resolve().relative_to(W.resolve())).replace('\\','/')==NATIVE[pin]
   assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
   done,sz,dp,ct=self.native_replay(c);assert not ct.get('CODE_ALIAS_R00',0)
   result={'kind':'native','certificate':c,'proved':done,'dependency_hashes':{pin}}
   self.metrics[pin]={'kind':'native','seconds':time.monotonic()-tick,'templates':len(done),'rows':sum(len(s['proof'])for s in c['templates'])}
  else:
   if pin in LEGACY:
    spec=LEGACY[pin];assert str((W/path).resolve().relative_to(W.resolve())).replace('\\','/')==spec['path']
    files=legacy_files(pin,c)
   else:
    assert str((W/path).resolve().relative_to(W.resolve())).replace('\\','/')==ROOT_PATH
    assert c['format']=='complete-canonical-u-alpha-chain-linked-v1'
    files=c['parent_files']
   assert set(files)==set(c['parent_pins'])
   dependency_hashes={pin}
   cmap=self.g['load_dag'](c);assert not any(t[0]=='VAR'for t in c['terms'])
   values=[];deps=[];calls={};gen=[]
   for j,row in enumerate(c['proof']):
    rule,args=row['rule'],row['args'];self.rows[rule]+=1
    if rule=='CALL':
     key=row['parent'];assert key in c['parent_pins']
     v=self.call(files[key],c['parent_pins'][key],row['export'],tuple(cmap[z]for z in args));deps.append([]);calls[j]=key
    elif rule=='MP':
     assert len(args)==2 and all(type(z)is int and 0<=z<j for z in args)
     x,v=self.g['unpack'](values[args[0]]);assert x==values[args[1]];deps.append(args)
    else:
     assert rule=='GEN'and len(args)==2
     label,prior=args;assert type(prior)is int and 0<=prior<j and self.g['ts'][cmap[label]][0]=='NUM'
     v=self.g['mk']('Q',cmap[label],values[prior]);deps.append([prior]);gen.append(self.g['ts'][cmap[label]][1])
    assert v==cmap[row['formula']],(path,j,rule);values.append(v)
   assert type(c['endpoint'])is int and c['endpoint']==len(values)-1
   assert values[-1]==cmap[c['output']]
   reached=set();todo=[c['endpoint']]
   while todo:
    j=todo.pop()
    if j not in reached:reached.add(j);todo.extend(deps[j])
   assert reached==set(range(len(values))),'unconsumed linked rows'
   used={calls[j]for j in reached if j in calls}
   for key in used:dependency_hashes.update(self.cache[c['parent_pins'][key]]['dependency_hashes'])
   assert set(c['parent_pins'].values())<=dependency_hashes,'advertised parent absent from actual closure'
   result={'kind':'linked','certificate':c,'formula':values[-1],'used':used,'gen_labels':gen,'dependency_hashes':dependency_hashes}
   self.metrics[pin]={'kind':'linked','rows':len(values),'reachable_rows':len(reached),'direct_parents':len(used),'seconds_including_dependencies':time.monotonic()-tick}
  self.cache[pin]=result;self.active.remove(pin);self.cap();return result
 def call(self,path,pin,selector,args=()):
  result=self.prove(path,pin);c=result['certificate']
  if result['kind']=='linked':
   assert args==()
   if 'export'in c:assert selector==c['export']
   else:assert pin in LEGACY and selector==LEGACY[pin]['selector'],'legacy endpoint must match fixed whitelist'
   return result['formula']
  assert isinstance(selector,str)and selector in result['proved'];s=result['proved'][selector]
  key=(pin,selector,args)
  if key in self.instances:return self.instances[key]
  assert len(args)==len(s['parameters'])and not s['guards']
  mapping=dict(zip(s['parameters'],args));mk=self.g['mk'];ts=self.g['ts']
  @lru_cache(None)
  def visit(j):
   if j in mapping:return mapping[j]
   t=c['terms'][j];assert t[0]in('NUM','I','Q','R','E')
   return mk(*t)if t[0]=='NUM'else mk(t[0],visit(t[1]),visit(t[2]))
  for a,b in s['disequalities']:
   aa,bb=ts[visit(a)],ts[visit(b)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1];self.guard_checks+=1
  v=visit(s['output']);self.instances[key]=v;return v
