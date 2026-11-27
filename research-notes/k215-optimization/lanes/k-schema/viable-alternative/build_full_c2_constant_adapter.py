"""Build only the exact C2 closed adapter; full dependencies require remote replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus'
START=time.monotonic();CAP=3*1048576
SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(path,pin):
 raw=path.read_bytes();assert len(raw)<=CAP and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
S=load(H/'x0-full-definition-block-v1.json',SP)
linkspec={
 'P':(E/'native-c2-whole-p-linked-certificate.json','e6fe1ab797285e1019c49ab4f581d12ee6e4df23534232e02f88f17b3208d19d'),
 'U':(H/'native-whole-c2-u-forward-linked-certificate.json','2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf'),
 'WITNESS':(H/'native-c2-partial-canonical-witness-linked-certificate.json','83f204507cddef975bdc29966c4c77776fbd7f82186f61e460a1d753c1249097')}
nativespec={
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'),
 'vac19':(M/'native-canonical-x0-premise-vacuity-certificate.json','b8c3a0884478d6246fe12db55a68e4fb16581215ec42797a993cda56d3781277'),
 'vac20_21':(M/'native-canonical-c2-empty-vacuity20-21-certificate.json','3257790c0f71359fdd414c81dab1af70e5ad20a8e51858a3c0f8f368a99d8973')}
links={k:load(*v)for k,v in linkspec.items()};nativecerts={k:load(*v)for k,v in nativespec.items()}
terms=[];pool={}
def t(*v):
 if v not in pool:assert len(terms)<50000;pool[v]=len(terms);terms.append(list(v))
 return pool[v]
def ci(c,j,bind=()):
 bs=dict(bind)
 @lru_cache(None)
 def rec(j):
  if j in bs:return bs[j]
  z=c['terms'][j]
  if z[0]=='NUM':assert type(z[1])is int and z[1]>=0;return t(*z)
  assert z[0]in('I','Q','R','E');return t(z[0],rec(z[1]),rec(z[2]))
 return rec(j)
N=lambda n:t('NUM',n);F=N(1);I=lambda a,b:t('I',a,b);Q=lambda z,b:t('Q',N(z),b);And=lambda a,b:I(I(a,I(b,F)),F);Ex=lambda z,b:I(Q(z,I(b,F)),F)
def imp(j):assert terms[j][0]=='I';return terms[j][1:]
def conj(j):
 x,f=imp(j);assert f==F;a,n=imp(x);b,f=imp(n);assert f==F;return a,b
def ex(j,z):
 q,f=imp(j);assert f==F and terms[q][:2]==['Q',N(z)];a,f=imp(terms[q][2]);assert f==F;return a
def allguard(j,z):assert terms[j][:2]==['Q',N(z)];return imp(terms[j][2])
HH=ci(S,284);C2=ci(S,13472);j=C2;ds={}
for z in(19,20,21):ds[z],j=allguard(j,z)
gs=[]
for _ in range(5):a,j=imp(j);gs.append(a)
full=j;Dn,j=conj(ex(j,22));Cn,j=conj(ex(j,23));Wn,j=conj(j);Pn,j=conj(j);Un,j=conj(j);Fn,Ed=conj(j)
assert [ds[z]for z in(19,20,21)]==[ci(S,j)for j in(8,13,18)]
assert gs==[ci(S,j)for j in(9559,10733,12280,12362,12418)]
assert [Dn,Cn,Wn,Pn,Un,Fn,Ed]==[ci(S,j)for j in(24,29,9646,11490,13199,13385,13437)]
checked={k:ci(c,c['output'])for k,c in links.items()};Po,pn=imp(checked['P']);Uo,un=imp(checked['U']);h,partial=imp(checked['WITNESS']);assert h==HH and pn==Pn and un==Un
partialbody=And(Cn,And(Wn,And(Po,And(Uo,And(Fn,Ed)))))
partialexpected=Ex(22,And(Dn,Ex(23,partialbody)))
assert partial==partialexpected and partial!=full
# Actual small native parents are replayed locally. P/U/witness remain explicit
# remote-check obligations; their conclusions are not counted as local proofs.
r=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(r.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(r.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
e={'__file__':str(r)};exec(compile(ast.Module(body=body,type_ignores=[]),str(r),'exec'),e);replay=e['ns']['replay'];done={}
for alias,c in nativecerts.items():done[alias],_,_,_=replay(c)
def native_formula(alias,name,args):
 c=nativecerts[alias];s=done[alias][name];assert not s['guards']and len(args)==len(s['parameters']);b=tuple(zip(s['parameters'],args))
 for x,y in s['disequalities']:
  a,v=terms[ci(c,x,b)],terms[ci(c,y,b)];assert a[0]==v[0]=='NUM'and a[1]!=v[1]
 return ci(c,s['output'],b)
rows=[]
def emit(rule,f,**kw):
 assert len(rows)<50000 and len(terms)<50000 and time.monotonic()-START<25;rows.append({'rule':rule,**kw,'formula':f});return len(rows)-1
def call(alias,name,args=()):return emit('CALL',native_formula(alias,name,args),parent=alias,export=name,args=list(args))
def mp(a,b):x,f=imp(rows[a]['formula']);assert x==rows[b]['formula'];return emit('MP',f,args=[a,b])
def gen(z,a):return emit('GEN',Q(z,rows[a]['formula']),args=[N(z),a])
def comp(a,b,c,p,q):return mp(mp(call('ops','composition',(a,b,c)),p),q)
@lru_cache(None)
def prove(a,b):
 if a==b:return call('ops','gamma0Identity',(a,))
 if(a,b)==(Po,Pn):return emit('IMPORT_REPLAYED_P',checked['P'])
 if(a,b)==(Uo,Un):return emit('IMPORT_REPLAYED_U',checked['U'])
 x,y=terms[a],terms[b];assert x[0]==y[0]
 if x[0]=='I':
  p=prove(y[1],x[1]);q=prove(x[2],y[2]);return mp(mp(call('ops','gamma0ImplicationCongruence',(x[1],y[1],x[2],y[2])),p),q)
 assert x[0]=='Q'and x[1]==y[1]and terms[x[1]][0]=='NUM';p=gen(terms[x[1]][1],prove(x[2],y[2]));return mp(call('ops','distribution',(x[2],y[2],x[1])),p)
maprow=prove(partial,full);wr=emit('IMPORT_REPLAYED_WITNESS',checked['WITNESS']);last=comp(HH,partial,full,wr,maprow);existence_row=last
current=full
for guard in reversed(gs):
 nxt=I(guard,current);last=comp(HH,current,nxt,last,call('ops','k',(current,guard)));current=nxt
closure_rows=[]
for z in(21,20,19):
 nxt=I(ds[z],current);last=comp(HH,current,nxt,last,call('ops','k',(current,ds[z])));current=nxt
 quantified=gen(z,last);dist=mp(call('ops','distribution',(HH,current,N(z))),quantified)
 vr=call('vac19'if z==19 else'vac20_21','canonicalEmptyClass17VacuousAt'+str(z));assert rows[vr]['formula']==I(HH,Q(z,HH))
 last=comp(HH,Q(z,HH),Q(z,current),vr,dist);current=Q(z,current);closure_rows.append(last)
assert current==C2 and rows[last]['formula']==I(HH,C2)
pins={k:v[1]for k,v in nativespec.items()};pins.update({k:v[1]for k,v in linkspec.items()})
definitions={'CanonicalEmptyClass17':HH,'PartialSameWitness22_23':partial,'FullSameWitness22_23':full,'ActualC2Constant13472':C2,'OldP':Po,'ActualP':Pn,'OldU':Uo,'ActualU':Un,'domains':{str(z):ds[z]for z in(19,20,21)},'outer_implication_guards':gs,'actual_output_fields':[Dn,Cn,Wn,Pn,Un,Fn,Ed]}
wrong_x0_output=I(HH,ci(S,14027))
packet={'format':'exact-full-c2-constant-linked-v1','status':'UNVERIFIED_FINAL_PENDING_REMOTE_DEPENDENCY_REPLAY','source_sha256':SP,'parent_pins':pins,'terms':terms,'proof':rows,'endpoint':last,'output':I(HH,C2),'definitions':definitions,'same_witness_map_row':maprow,'full_existence_row':existence_row,'closure_rows':closure_rows,'meaning':'Canonical EmptyClass(X17) implies the literal complete C2 constant-map clause13472, using the same graph22/support23. Final proof status requires remote replay of all linked P/U/witness dependencies.'}
def check(c,closed_imports):
 assert c['format']==packet['format']and c['source_sha256']==SP and c['parent_pins']==pins and c['definitions']==definitions and c['terms']==terms
 out=[];imports=[];gens=[]
 for j,r in enumerate(c['proof']):
  rule=r['rule']
  if rule.startswith('IMPORT_REPLAYED_'):
   key=rule[16:];assert key in closed_imports and set(r)=={'rule','formula'};f=closed_imports[key];imports.append(key)
  elif rule=='CALL':f=native_formula(r['parent'],r['export'],r['args'])
  elif rule=='MP':a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,f=imp(out[a]);assert x==out[b]
  else:
   assert rule=='GEN';z,a=r['args'];assert type(a)is int and 0<=a<j and terms[z][0]=='NUM';f=t('Q',z,out[a]);gens.append(terms[z][1])
  assert f==r['formula'];out.append(f)
 assert sorted(imports)==['P','U','WITNESS']and gens==[23,22,21,20,19]
 assert c['endpoint']==len(out)-1 and out[-1]==c['output']==I(HH,C2)
 assert out[c['same_witness_map_row']]==I(partial,full)and out[c['full_existence_row']]==I(HH,full)
 assert c['closure_rows']==closure_rows
 return out
check(packet,checked);negative=[]
def reject(name,change):
 c=copy.deepcopy(packet);change(c)
 try:check(c,checked)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('bad adapter accepted',name))
for key in checked:
 j=next(j for j,r in enumerate(rows)if r['rule']=='IMPORT_REPLAYED_'+key);reject('missing '+key,lambda c,j=j:c['proof'][j].__setitem__('rule','HYP'))
for j,r in enumerate(rows):
 if r['rule']=='GEN':reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,N(17)))
for z in(19,20,21):
 j=next(j for j,r in enumerate(rows)if r.get('export')=='canonicalEmptyClass17VacuousAt'+str(z));reject('unpaid vacuity '+str(z),lambda c,j=j:c['proof'][j].__setitem__('rule','HYP'))
mi=next(j for j,r in enumerate(rows)if r['rule']=='MP');reject('self MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('P substituted for U',lambda c:c['definitions'].__setitem__('ActualU',Pn))
reject('missing witness support',lambda c:c.__setitem__('output',I(HH,full)))
reject('full X0 instead of C2',lambda c:c.__setitem__('output',wrong_x0_output))
reject('forged P dependency',lambda c:c['parent_pins'].__setitem__('P','0'*64))
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode();assert len(raw)<CAP and time.monotonic()-START<25
with(H/'native-full-c2-constant-linked-certificate.json').open('xb')as f:f.write(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'LOCAL_ADAPTER_ONLY_PASS_FINAL_UNVERIFIED','certificate_sha256':hashlib.sha256(raw).hexdigest(),'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':len(rows),'same_witnesses':[22,23],'GEN':[23,22,21,20,19],'locally_replayed_native_parents':{k:len(v)for k,v in done.items()},'remote_pending_links':{k:v[1]for k,v in linkspec.items()},'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Conditional closed adapter checked locally against exact linked conclusions; fullC2 proof remains UNVERIFIED_FINAL until actual remote dependencies replay.'}
with(H/'native-full-c2-constant-adapter-check.json').open('x')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
