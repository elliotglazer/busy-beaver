"""Bounded source reconstruction and hash-cached native/linked proof validation."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import ast,hashlib,json,time
W=Path(__file__).resolve().parents[3]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def source_context():
 SOURCE={
 'output_intake':(W/'lanes/integration/q-canonical-output-p-intake/output-p-intake.json','2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'),
 'canonical':(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
 'whole_u':(E/'native-canonical-u-existsupport4097-to32-linked-certificate.json','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'),
 'fields':(E/'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'),
 'intake':(E/'canonical-input-p-p0-source-intake.json','a0e3fad7dd2ec7f5bff5d6b370597bc290d7f5eb5609fcbf691d147ebe01107d'),
 'checker':(M/'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
 'native_reader':(E/'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
 'native_base':(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
 'source_audit':(K/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29'),
 'grammar':(K/'expand_supported_definition_block_v1.py','f89cc489e62d94443b1608da5dcb26dc5917a6b9ac008a9cfa018da2434ed51b'),
 'comprehension':(W/'lanes/equality-seed/full-q/concrete-interpretation/finite-comprehension-list.txt','3782eb6fa0d7e0ec0e5dd0228e0bba1a9cb1cc980dd52c7c78ba743f4161f528')}
 def load(path,pin):
  raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  c=json.loads(raw);assert len(c.get('terms',[]))<50000;return c
 for path,pin in SOURCE.values():assert path.stat().st_size<3*1048576 and sha(path)==pin
 src={k:load(*SOURCE[k])for k in ['canonical','whole_u','fields','intake','output_intake']}
 ts=[];pool={}
 def mk(*t):
  if t not in pool:
   assert len(ts)<50000;pool[t]=len(ts);ts.append(t)
  return pool[t]
 def N(n):return mk('NUM',n)
 F=N(1)
 def I(a,b):return mk('I',a,b)
 def Q(v,a):return mk('Q',N(v),a)
 def R(a,b):return mk('R',N(a),N(b))
 def neg(a):return I(a,F)
 def AND(a,b):return neg(I(a,neg(b)))
 def OR(a,b):return I(neg(a),b)
 def IFF(a,b):return AND(I(a,b),I(b,a))
 def EX(v,b):return neg(Q(v,neg(b)))
 def unpack(j,tag='I'):
  t=ts[j];assert t[0]==tag;return t[1:]
 def both(j):
  a,f=unpack(j);assert f==F;a,b=unpack(a);b,f=unpack(b);assert f==F;return a,b
 def qbody(j):
  v,b=unpack(j,'Q');assert ts[v][0]=='NUM';return ts[v][1],b
 def all_d(j,v):
  z,b=qbody(j);assert z==v;return unpack(b)
 def exbody(j,v):
  q,f=unpack(j);assert f==F;z,b=qbody(q);assert z==v;b,f=unpack(b);assert f==F;return b
 def load_dag(c):
  out=[]
  for j,t in enumerate(c['terms']):
   assert t[0]in('NUM','VAR','I','Q','R','E')
   if t[0]in('NUM','VAR'):out.append(mk(*t))
   else:
    assert len(t)==3 and all(type(x)is int and 0<=x<j for x in t[1:]);out.append(mk(t[0],out[t[1]],out[t[2]]))
  return out
 maps={k:load_dag(c)for k,c in src.items()}
 def at(k,j):return maps[k][j]
 @lru_cache(None)
 def free(j):
  t=ts[j]
  if t[0]=='NUM':assert j==F;return frozenset()
  if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
  if t[0]=='I':return free(t[1])|free(t[2])
  assert t[0]=='Q';return free(t[2])-{ts[t[1]][1]}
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
  assert t[0]=='Q';v=ts[t[1]][1];body=t[2];assert v!=a
  if v==b:
   z=max(labels(body)|{a,b})+1;captures.append([a,b,v,z]);body=sub(body,v,z);v=z
  return Q(v,sub(body,a,b))
 def clauses(j):
  out=[]
  for _ in range(10):a,j=both(j);out.append(a)
  return out+[j]
 def fields(j):
  dr,j=all_d(j,29);ds,j=all_d(j,30);ws,j=unpack(j);ps,j=unpack(j)
  dt,j=both(exbody(j,31));du,j=both(exbody(j,32));wt,j=both(j);pt,union=both(j)
  return[dr,ds,ws,ps,dt,du,wt,pt,union]
 def pparts(j):
  a,_=qbody(j);da,j=all_d(j,a);b,_=qbody(j);db,j=all_d(j,b);well,j=unpack(j);ss,p0=unpack(j);return(a,b,da,db,well,ss,p0)
 old=at('whole_u',src['whole_u']['definitions']['OutputWholeU']);new=at('canonical',9325)
 j=at('canonical',9457)
 for side in src['intake']['source_path']['to_literal_U9325_ast_child_path']:
  assert side in(1,2)and ts[j][0]in('I','Q');j=ts[j][side]
 assert j==new
 of,nf=fields(old),fields(new)
 assert of==[at('fields',x)for x in src['fields']['definitions']['old_fields']]
 assert nf==[at('canonical',x)for x in[723,728,3209,8084,1006,1011,4246,9292,9301]]
 cp,tp=pparts(nf[3]),pparts(of[3]);assert cp[:2]==(31,32)and tp[:2]==(26,27)
 assert cp[-1]==at('canonical',8078)and tp[-1]==at('fields',1836)
 common=sub(cp[-1],31,26);assert sub(common,32,27)==common
 output_cp,output_tp=pparts(nf[7]),pparts(of[7])
 assert output_cp[:2]==(33,34)and output_tp[:2]==(28,29)
 assert nf[7]==at('canonical',9292)and of[7]==at('fields',2923)
 output_original=output_cp[-1];output_source=output_tp[-1]
 assert output_original==at('canonical',9286)and output_source==at('fields',2917)
 output_target=sub(output_original,33,28)
 assert sub(output_target,34,29)==output_target
 assert free(output_source)==free(output_target)=={1,28}
 output_defs=src['output_intake']['definitions']
 for k,v in [('IntermediateP0_2917',output_source),('RetainedCanonicalP0',output_target),('OriginalCanonicalP0_9286',output_original)]:assert at('output_intake',output_defs[k])==v
 assert at('output_intake',output_defs['P0_covariant_required'])==I(output_source,output_target)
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
   assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
   done,sz,dp,ct=self.native_replay(c);assert not ct.get('CODE_ALIAS_R00',0)
   result={'kind':'native','certificate':c,'proved':done,'dependency_hashes':{pin}}
   self.metrics[pin]={'kind':'native','seconds':time.monotonic()-tick,'templates':len(done),'rows':sum(len(s['proof'])for s in c['templates'])}
  else:
   legacy={
    '0a8a8092e79c9e514aba4be2db2b16a768ccac109b3105553a27976b3cacce31':'exact-canonical-input-p-gamma5-inner-domain-prefix-v1',
    '08051c118e36fbc17f6e3ee7b29eb5b66e5817fb7aeed7953e1b5bdabe274a57':'exact-canonical-input-p-gamma5-parameter-domain-prefix-v1'}
   if pin in legacy:
    assert c['format']==legacy[pin]
    files={'domain':'lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json','ops':'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'}
    assert c['parent_pins']=={'domain':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
   else:
    domain_pins={'96ea0fcb28183fffa52058d9681fbb008843416849cd144333f272f21d46e150','53a364283ea205e6b5c1b0b9b2e08d3484406f2af750fe74028133ab0946dd1d'}
    if c['format']=='enclosing-output-p-domain-linked-v1':assert pin in domain_pins
    else:assert c['format'].startswith(('complete-canonical-input-p-','complete-canonical-output-p-'))and c['format'].endswith('-linked-v1')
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
    elif rule=='IMPORT_COMPONENT':
     # Legacy notation for a proved closed component endpoint, not a rule axiom.
     assert pin=='eaffb80b79305c73f258a934ef57058eff95deaddf69b4e86d8d46f9c9f3261d'and args==[]
     key=row['component'];assert key in('inner_domains','parameter_domains')
     imported=self.prove(files[key],c['parent_pins'][key]);assert imported['kind']=='linked'
     v=imported['formula'];deps.append([]);calls[j]=key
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
   else:assert selector=={'endpoint':c['endpoint'],'output':c['output']},'legacy endpoint must be explicit'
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
