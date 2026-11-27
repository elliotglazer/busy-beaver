"""Independent exact Range source reconstruction and strict native replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import ast,copy,hashlib,json,time
W=Path(__file__).resolve().parents[3];H=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
started=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
CP='f2a4662f9955d27d91e9d513a55261550c31831c0d07728f3afeb1b0a4f799d6'
PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
C=load(H/'native-actual-c2-range-conversion-certificate.json',CP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);S=load(K/'x0-full-definition-block-v1.json',SP)
reader=M/'check-native-library-q218.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
assert hashlib.sha256((H/'review_native_implication_transport.py').read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
prefix=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 prefix.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
NAMES=['oldRange22X17Y20ToActualC2Range','actualC2RangeToOldRange22X17Y20']
# Navigate the actual C2 wrappers; retrieve Fun's left conjunction member.
st=S['terms'];F=next(j for j,t in enumerate(st) if t==['NUM',1])
def si(j):assert st[j][0]=='I';return st[j][1:]
def sand(j):
 a,f=si(j);assert f==F;x,nb=si(a);y,f=si(nb);assert f==F;return x,y
def sall(j,label):
 assert st[j][0]=='Q' and st[st[j][1]]==['NUM',label];return si(st[j][2])[1]
def sex(j,label):
 a,f=si(j);assert f==F and st[a][0]=='Q' and st[st[a][1]]==['NUM',label]
 body,f=si(st[a][2]);assert f==F;return body
at=S['roots']['X0Constant_X17']
for label in (19,20,21):at=sall(at,label)
for role in ('WellY','PY','UY','ClassY','SingletonY'):at=si(at)[1]
at=sand(sex(at,22))[1];at=sand(sex(at,23))[1]
for role in ('WellGraph','PGraph','UGraph'):at=sand(at)[1]
FUN,EDGES=sand(at);RANGE,TOTAL=sand(FUN)
assert (FUN,RANGE)==(13385,13276)
def check(c):
 assert time.monotonic()-started<24
 assert len(c['templates'])==99 and c['roots']==NAMES
 assert c['templates'][:97]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms']
 assert c['parent_certificate_sha256']==PP and c['definition_source_sha256']==SP
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert c['actual_c2_source_term']==RANGE and c['actual_c2_fun_source_term']==FUN
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 num=lambda n:pool['NUM',n];op=lambda k,a,b:pool[k,a,b]
 I=lambda a,b:op('I',a,b);Q=lambda n,a:op('Q',num(n),a);R=lambda a,b:op('R',num(a),num(b))
 N=lambda a:I(a,num(1));And=lambda a,b:N(I(a,N(b)));Or=lambda a,b:I(N(a),b)
 Iff=lambda a,b:And(I(a,b),I(b,a));Ex=lambda n,a:N(Q(n,N(a)))
 def Nb(q,x,y):return And(Q(q,Iff(R(x,q),R(y,q))),Q(q,Iff(R(q,x),R(q,y))))
 # Old fixed-binding source convention; no author constructor imported.
 D0=lambda x:Q(2,I(R(1,2),R(x,2)))
 AD0=lambda x,a:Q(x,I(D0(x),a))
 ED0=lambda x,a:Ex(x,And(D0(x),a))
 SG0=lambda x,s:AD0(10,Iff(R(s,10),Nb(100,10,x)))
 DB0=lambda x,y,s:AD0(10,Iff(R(s,10),Or(Nb(100,10,x),Nb(100,10,y))))
 def AP0(row,x,y):
  pair=ED0(8,ED0(9,And(SG0(x,8),And(DB0(x,y,9),DB0(8,9,5)))))
  return ED0(5,And(R(row,5),pair))
 old=AD0(6,AD0(7,I(AP0(22,6,7),And(AP0(17,6,6),AP0(20,7,7)))))
 # Actual C2 has five active ordinary binders before Range's first member.
 def D(x,d):return Q(19+d,I(R(1,19+d),R(x,19+d)))
 def AD(d,body):
  x=19+d;return Q(x,I(D(x,d+1),body(x,d+1)))
 def ED(d,body):
  x=19+d;return Ex(x,And(D(x,d+1),body(x,d+1)))
 def SG(x,s,d):return AD(d,lambda k,e:Iff(R(s,k),Nb(4096,k,x)))
 def DB(x,y,s,d):return AD(d,lambda k,e:Iff(R(s,k),Or(Nb(4096,k,x),Nb(4096,k,y))))
 def AP(row,x,y,d):
  return ED(d,lambda p,e:And(R(row,p),ED(e,lambda s,f:ED(f,lambda t,g:And(SG(x,s,g),And(DB(x,y,t,g),DB(s,t,p,g)))))))
 new=AD(5,lambda x,d:AD(d,lambda y,e:I(AP(22,x,y,e),And(AP(17,x,x,e),AP(20,y,y,e)))))
 @lru_cache(None)
 def imp(j):
  t=st[j];return pool[tuple(t)] if t[0]=='NUM' else pool[t[0],imp(t[1]),imp(t[2])]
 assert new==imp(RANGE)
 assert c['definitions']=={'OldFixedRange22X17Y20':old,'ActualC2Range':new}
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t==['NUM',1];return frozenset()
  if t[0]=='R':
   assert all(ts[k][0]=='NUM' and ts[k][1]>0 for k in t[1:]);return frozenset(ts[k][1] for k in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q' and ts[t[1]][0]=='NUM' and ts[t[1]][1]>0
  return fv(t[2])-{ts[t[1]][1]}
 assert fv(old)==fv(new)=={1,17,20,22}
 for sc,a,b in zip(c['templates'][-2:],[old,new],[new,old]):
  assert sc['parameters']==sc['guards']==[] and sc['output']==I(a,b)
  assert all(ts[x][0]==ts[y][0]=='NUM' and ts[x][1]!=ts[y][1] for x,y in sc['disequalities'])
  assert all(r['rule'] in ('CALL','MP','GEN','SYM') for r in sc['proof'])
  assert all(r['args'][0] in {s['name'] for s in P['templates']} for r in sc['proof'] if r['rule']=='CALL')
 done,sizes,depths,counts=replay(c)
 return {'old_range':old,'actual_range':new,'actual_fun_source':FUN,'actual_range_source':RANGE,'free_labels':[1,17,20,22],
 'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'rules':dict(Counter(r['rule'] for r in s['proof']))} for s in c['templates'][-2:]}}
result=check(C);neg=[]
for mode in ('source_root','source_fun','definition_swap','wrong_endpoint','open_HYP','unknown_SUBST','self_MP','free22_GEN','wrong_probe','wrong_graph'):
 d=copy.deepcopy(C);s=d['templates'][-2];pool={tuple(t):j for j,t in enumerate(d['terms'])}
 if mode=='source_root':d['actual_c2_source_term']=FUN
 elif mode=='source_fun':d['actual_c2_fun_source_term']=RANGE
 elif mode=='definition_swap':d['definitions']['ActualC2Range']=d['definitions']['OldFixedRange22X17Y20']
 elif mode=='wrong_endpoint':s['output']=d['templates'][-1]['output']
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='unknown_SUBST':s['proof'][0]['rule']='SUBST'
 elif mode=='self_MP':
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='MP');r['args'][0]=j
 elif mode=='free22_GEN':next(r for r in s['proof'] if r['rule']=='GEN')['args'][0]=pool['NUM',22]
 elif mode=='wrong_probe':next(r for r in s['proof'] if r['rule']=='CALL' and r['args'][0]=='neighborhoodProbe100To4096')['args'][1][0]=pool['NUM',100]
 else:d['terms'][pool['NUM',22]]=['NUM',23]
 try:check(d)
 except (AssertionError,KeyError,IndexError,ValueError):neg.append(mode)
 else:raise AssertionError(('accepted mutation',mode))
for side,j in [(0,0),(0,20),(0,40),(0,60),(0,80),(0,100),(0,114),(1,0),(1,57),(1,114)]:
 d=copy.deepcopy(C);del d['templates'][-2+side]['disequalities'][j]
 try:check(d)
 except (AssertionError,KeyError,IndexError,ValueError):neg.append('missing_guard_'+str(side)+'_'+str(j))
 else:raise AssertionError(('unused guard',side,j))
assert time.monotonic()-started<25
result.update(status='INDEPENDENT_ACTUAL_C2_RANGE_CONVERSION_PASS',certificate_sha256=CP,parent_sha256=PP,source_sha256=SP,checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),templates_replayed=99,strict_reader_without_R00_alias=True,negative_controls=neg,seconds=time.monotonic()-started,scope='Exact old fixed Range(graph22,X17,Y20) and actual C2 Range directions only. No Total/Fun, paid free-role witness specialization, P/U/support typing, X0 or kernel claim.')
print(json.dumps(result,indent=2))
