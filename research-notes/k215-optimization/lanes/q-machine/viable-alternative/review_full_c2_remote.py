"""Independent full literal C2 closure. Full positive replay is AWS-only."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime, timezone
import ast, copy, hashlib, json, sys, time

THIS=Path(__file__).resolve(); OWN=THIS.parent; W=OWN.parents[2]
K=W/'lanes/k-schema/viable-alternative'; M=W/'lanes/logical-basis/bb195-metatheory'
E=W/'lanes/equality-seed/full-q-n-calculus'; KL=W/'lanes/k214-lean'
assert sys.argv[1:]==['--remote-full-replay'], 'This full dependency audit must run on AWS.'
START=time.monotonic(); CAP=3*1048576
PIN='fb3c965e6c0a4be7024f5d95c846a89a5902eb3c39fdcb6fb2489a7d2c6cc57a'
SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
UP='2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf'
PP='e6fe1ab797285e1019c49ab4f581d12ee6e4df23534232e02f88f17b3208d19d'
WP='83f204507cddef975bdc29966c4c77776fbd7f82186f61e460a1d753c1249097'
RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
read_paths=set()
def opened(event,args):
 if event=='open' and isinstance(args[0],str):
  p=Path(args[0])
  try: p=p.resolve(); p.relative_to(W)
  except (ValueError,OSError): return
  if p.is_file(): read_paths.add(p)
sys.addaudithook(opened)
def load(p,pin):
 raw=p.read_bytes(); assert len(raw)<=CAP and hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
def prefix(p,pin,args=()):
 raw=p.read_bytes(); assert len(raw)<=CAP and hashlib.sha256(raw).hexdigest()==pin
 text=raw.decode('utf-8-sig'); assert text.count('\nnegative=[]')==1
 env={'__file__':str(p)}; saved=sys.argv
 try:
  sys.argv=[str(p),*args]
  exec(compile(text.split('\nnegative=[]')[0],str(p),'exec'),env)
 finally: sys.argv=saved
 assert time.monotonic()-START<120
 return env

# Each unchanged independent reader replays all of its finite dependencies.
# There is no semantic memo hook and no receipt used as a proof.
u=prefix(M/'check-whole-c2-u-forward-independent.py',
 'd1ce4a41a75d5d07be86098f4c15bc419d076332ebb258b06dfaec7dd0514b18',
 (UP,'lanes/q-machine/viable-alternative/whole-output-pt-independent-review.txt',
  '6fd66954222e92d09e48a72cedd2e277894823a2dd64d90a9bf39c4de32c5bcc'))
timings={'U':time.monotonic()-START}
print(json.dumps({'stage':'whole U replayed','elapsed':timings['U']}),flush=True)
p=prefix(KL/'check-shallow-whole-p-independent.py',
 '76a754d51f09ccd89e0bbc7f8717020a57a14721a41867446894feeeb167a492')
timings['P']=time.monotonic()-START
print(json.dumps({'stage':'whole P replayed','elapsed':timings['P']}),flush=True)
w=prefix(M/'check-c2-partial-canonical-witness-independent.py',
 '97a7a9ad345820f4d07158064668b9e2c02c15508331a28ef6af4b5c466e893a')
timings['witness']=time.monotonic()-START
assert u['out'][-1]==u['I'](u['oldU'],u['actualU'])
assert p['whole'](p['C'])==p['i'](p['op'],p['np'])
assert w['rows'][-1]==w['i'](w['HH'],w['new'])

# Independent bounded syntax pool. Metavariables in finite native libraries
# are instantiated at CALL; the literal source and final conclusion are fixed.
ct=[];pool={}
def mk(*t):
 if t not in pool:
  assert len(ct)<50000; pool[t]=len(ct);ct.append(t)
 return pool[t]
def integer(x): return type(x)is int and x>=0
def local(c):
 assert len(c['terms'])<=50000
 out=[]
 for j,t in enumerate(c['terms']):
  if t[0]=='NUM': assert len(t)==2 and integer(t[1]); v=mk(*t)
  elif t[0]=='VAR': assert len(t)==2 and isinstance(t[1],str);v=mk(*t)
  else:
   assert len(t)==3 and t[0]in('I','Q','R','E')
   assert all(integer(k)and k<j for k in t[1:])
   v=mk(t[0],out[t[1]],out[t[2]])
  out.append(v)
 return out
def ci(c,j):
 @lru_cache(None)
 def go(k):
  assert integer(k)and k<len(c['terms']);t=c['terms'][k]
  if t[0]=='NUM':assert len(t)==2 and integer(t[1]);return mk(*t)
  if t[0]=='VAR':assert len(t)==2 and isinstance(t[1],str);return mk(*t)
  assert len(t)==3 and t[0]in('I','Q','R','E')and all(integer(a)and a<k for a in t[1:])
  return mk(t[0],go(t[1]),go(t[2]))
 return go(j)
N=lambda n:mk('NUM',n); F=N(1)
I=lambda a,b:mk('I',a,b); Q=lambda n,a:mk('Q',N(n),a)
And=lambda a,b:I(I(a,I(b,F)),F); Ex=lambda n,a:I(Q(n,I(a,F)),F)
def im(j): assert ct[j][0]=='I';return ct[j][1:]
def conj(j):
 n,f=im(j);assert f==F; a,nb=im(n);b,f=im(nb);assert f==F;return a,b
def ex(j,z):
 q,f=im(j);assert f==F and ct[q][:2]==('Q',N(z))
 a,f=im(ct[q][2]);assert f==F;return a
def allg(j,z):assert ct[j][:2]==('Q',N(z));return im(ct[j][2])
@lru_cache(None)
def fv(j):
 t=ct[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]in('R','E'):
  assert ct[t[1]][0]==ct[t[2]][0]=='NUM'
  return frozenset((ct[t[1]][1],ct[t[2]][1]))
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q' and ct[t[1]][0]=='NUM';return fv(t[2])-{ct[t[1]][1]}
S=load(K/'x0-full-definition-block-v1.json',SP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',OP)
sm=local(S);om={k:ci(O,k)for k in(7415,18676)};HH=sm[284];C2=sm[13472]
assert S['roots']['EmptyClass_X17']==284 and S['roots']['X0Constant_X17']==13472
j=C2;domains={}
for z in (19,20,21):domains[z],j=allg(j,z)
guards=[]
for _ in range(5):a,j=im(j);guards.append(a)
full=j;d,j=conj(ex(full,22));s,j=conj(ex(j,23));well,j=conj(j);pn,j=conj(j);un,j=conj(j);fun,edge=conj(j)
assert [domains[z]for z in(19,20,21)]==[sm[k]for k in(8,13,18)]
assert guards==[sm[k]for k in(9559,10733,12280,12362,12418)]
fields=[d,s,well,pn,un,fun,edge]
assert fields==[sm[k]for k in(24,29,9646,11490,13199,13385,13437)]
assert full==sm[13461] and fv(HH)=={1,17} and fv(C2)=={1,17}
pc=p['C'];uc=u['C'];wc=w['L']
closed={'P':ci(pc,pc['output']),'U':ci(uc,uc['output']),'WITNESS':ci(wc,wc['output'])}
po,pn2=im(closed['P']);uo,un2=im(closed['U']);h,partial=im(closed['WITNESS'])
assert po==om[7415] and uo==om[18676] and pn2==pn and un2==un and h==HH
assert partial==Ex(22,And(d,Ex(23,And(s,And(well,And(po,And(uo,And(fun,edge))))))))
assert partial!=full and fv(partial)==fv(full)=={1,17,19,20}

spec={
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'),
 'vac19':(M/'native-canonical-x0-premise-vacuity-certificate.json','b8c3a0884478d6246fe12db55a68e4fb16581215ec42797a993cda56d3781277'),
 'vac20_21':(M/'native-canonical-c2-empty-vacuity20-21-certificate.json','3257790c0f71359fdd414c81dab1af70e5ad20a8e51858a3c0f8f368a99d8973')}
reader=M/'check-native-library-q218.py';raw=reader.read_bytes();assert hashlib.sha256(raw).hexdigest()==RP
body=[]
for st in ast.parse(raw.decode('utf-8-sig')).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];certs={k:load(*v)for k,v in spec.items()};done={}
for k,c in certs.items():done[k],_,_,_=replay(c)
def call(alias,name,args):
 assert alias in spec
 c=certs[alias];assert name in done[alias];s=done[alias][name]
 assert not s['guards']and len(args)==len(s['parameters']);sub=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def subterm(j):
  if j in sub:return sub[j]
  t=c['terms'][j]
  if t[0]in('NUM','VAR'):return mk(*t)
  return mk(t[0],subterm(t[1]),subterm(t[2]))
 for a,b in s['disequalities']:
  x,y=ct[subterm(a)],ct[subterm(b)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return subterm(s['output'])
for z in (19,20,21):
 assert call('vac19'if z==19 else'vac20_21','canonicalEmptyClass17VacuousAt'+str(z),())==I(HH,Q(z,HH))
pins={k:v[1]for k,v in spec.items()};pins.update(P=PP,U=UP,WITNESS=WP)
C=load(K/'native-full-c2-constant-linked-certificate.json',PIN)
defs={'CanonicalEmptyClass17':HH,'PartialSameWitness22_23':partial,'FullSameWitness22_23':full,'ActualC2Constant13472':C2,'OldP':po,'ActualP':pn,'OldU':uo,'ActualU':un}
stages=[];current=full
for g in reversed(guards):current=I(g,current);stages.append(I(HH,current))
closures=[]
for z in (21,20,19):current=Q(z,I(domains[z],current));closures.append(I(HH,current))
assert current==C2
def check(c):
 assert c['format']=='exact-full-c2-constant-linked-v1' and c['source_sha256']==SP and c['parent_pins']==pins
 cm=local(c);dd=c['definitions']
 assert set(dd)==set(defs)|{'domains','outer_implication_guards','actual_output_fields'}
 assert {k:cm[dd[k]]for k in defs}==defs
 assert {int(k):cm[v]for k,v in dd['domains'].items()}==domains
 assert [cm[v]for v in dd['outer_implication_guards']]==guards and [cm[v]for v in dd['actual_output_fields']]==fields
 out=[];imports=[];gens=[];vacuities=[]
 for j,r in enumerate(c['proof']):
  rule=r['rule']
  if rule.startswith('IMPORT_REPLAYED_'):
   key=rule[len('IMPORT_REPLAYED_'):];assert key in closed and set(r)=={'rule','formula'}
   f=closed[key];imports.append(key)
  elif rule=='CALL':
   assert set(r)=={'rule','parent','export','args','formula'}
   f=call(r['parent'],r['export'],tuple(cm[k]for k in r['args']))
   if r['parent'].startswith('vac'):vacuities.append(r['export'])
  elif rule=='MP':
   assert set(r)=={'rule','args','formula'}and len(r['args'])==2;a,b=r['args']
   assert type(a)is type(b)is int and 0<=a<j and 0<=b<j
   prem,f=im(out[a]);assert prem==out[b]
  else:
   assert rule=='GEN'and set(r)=={'rule','args','formula'}and len(r['args'])==2
   z,a=r['args'];assert type(a)is int and 0<=a<j and ct[cm[z]][0]=='NUM'
   f=mk('Q',cm[z],out[a]);gens.append(ct[cm[z]][1])
  assert f==cm[r['formula']];out.append(f)
 assert sorted(imports)==['P','U','WITNESS']and gens==[23,22,21,20,19]
 assert vacuities==['canonicalEmptyClass17VacuousAt'+str(z)for z in(21,20,19)]
 assert len(out)==124 and c['endpoint']==123 and out[-1]==cm[c['output']]==I(HH,C2)
 assert out[c['same_witness_map_row']]==I(partial,full)and out[c['full_existence_row']]==I(HH,full)
 assert len(c['closure_rows'])==3 and [out[j]for j in c['closure_rows']]==closures
 assert all(f in out for f in stages)
 return out
out=check(C);negative=[]
def put(c,j):
 tt=c['terms'];seen={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ct[v];a=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if a not in seen:seen[a]=len(tt);tt.append(list(a))
  return seen[a]
 return go(j)
def wrong(c,f):c['output']=put(c,f);c['proof'][-1]['formula']=c['output']
def reject(name,edit):
 assert time.monotonic()-START<120;c=copy.deepcopy(C);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
for key in ('P','U','WITNESS'):
 j=next(j for j,r in enumerate(C['proof'])if r['rule']=='IMPORT_REPLAYED_'+key)
 reject('unproved '+key,lambda c,j=j:c['proof'][j].__setitem__('rule','HYP'))
 reject('cyclic extra import argument '+key,lambda c,j=j:c['proof'][j].__setitem__('args',[123]))
 reject('forged parent '+key,lambda c,key=key:c['parent_pins'].__setitem__(key,'0'*64))
for j,r in enumerate(C['proof']):
 if r['rule']=='GEN':
  reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(c,N(17))))
  reject('forward GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(1,123))
for z in (19,20,21):
 j=next(j for j,r in enumerate(C['proof'])if r.get('export')=='canonicalEmptyClass17VacuousAt'+str(z))
 reject('missing paid EC vacuity '+str(z),lambda c,j=j:c['proof'][j].__setitem__('rule','HYP'))
reject('Class premise smuggled in',lambda c:wrong(c,I(And(sm[S['roots']['Class_X17']],HH),C2)))
reject('only existence without outer closure',lambda c:wrong(c,I(HH,full)))
reject('only partial witness',lambda c:wrong(c,I(HH,partial)))
reject('entire X0 overclaim',lambda c:wrong(c,I(HH,sm[14027])))
reject('reversed theorem',lambda c:wrong(c,I(C2,HH)))
reject('old U retained',lambda c:c['definitions'].__setitem__('ActualU',c['definitions']['OldU']))
reject('P in place of U',lambda c:c['definitions'].__setitem__('ActualU',c['definitions']['ActualP']))
reject('removed source guard',lambda c:c['definitions']['outer_implication_guards'].pop())
mi=next(j for j,r in enumerate(C['proof'])if r['rule']=='MP')
reject('self MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('unchecked raw substitution',lambda c:c['proof'][mi].__setitem__('rule','SUBST'))
reject('wrong source pin',lambda c:c.__setitem__('source_sha256','0'*64))
assert time.monotonic()-START<120
# Record the actual transport footprint separately from logical proof roots.
footprint=[]
for path in sorted(read_paths):
 if path==THIS:continue
 raw=path.read_bytes();footprint.append({'path':path.relative_to(W).as_posix(),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)})
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_LITERAL_FULL_C2_PASS','certificate_sha256':PIN,'reviewer_sha256':hashlib.sha256(THIS.read_bytes()).hexdigest(),'source_sha256':SP,'premise_EC':284,'target_C2':13472,'native_roots':{k:v[1]for k,v in spec.items()},'replayed_link_roots':{'P':PP,'U':UP,'WITNESS':WP},'new_rows':124,'same_witnesses':[22,23],'closed_GEN_order':[23,22,21,20,19],'outer_domain_guards':[8,13,18],'outer_implication_guards':[9559,10733,12280,12362,12418],'actual_witness_fields':[24,29,9646,11490,13199,13385,13437],'final_free_labels':sorted(fv(C2)),'negative_controls':negative,'timings':timings,'seconds':time.monotonic()-START,'actual_read_footprint':footprint,'scope':'Literal EC284 implies full C2 clause13472 through actual closed finite native proofs and links. No full X0, full Q interpretation, global resource bound, machine transfer or Lean/kernel claim.'}
assert report['seconds']<120
with(OWN/'full-c2-remote-independent-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k!='actual_read_footprint'},indent=2))
