"""Independent typed row-by-row C3 P outer-cycle review, bounded shared DAGs only."""
from pathlib import Path
from functools import lru_cache
from collections import Counter,defaultdict
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];Q=W/'lanes/q-machine/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='c7c6d53bded9484ab0ae9fbe4643bf8812906551eaba60790662ddb55d467953';OP='a253d7f2ea526294fe87cf1fb8c02f41e3e965518c8f4e6a45020c3355a920b9';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,pin):
 r=p.read_bytes();assert len(r)<3*2**20 and hashlib.sha256(r).hexdigest()==pin;return json.loads(r)
C=load(Q/'native-c3-cycle-p-outer-certificate.json',CP);O=load(E/'native-c2-whole-p-both-outer-certificate.json',OP);P=load(H/'native-neighborhood-probe-change-certificate.json',PP)
assert len(O['templates'])==98 and O['templates'][:97]==P['templates']and O['terms'][:len(P['terms'])]==P['terms']
old=O['templates'][-1];assert old['name']=='c2WholePBothOuter17_20To24_25'and len(old['proof'])==18324 and len(old['disequalities'])==121 and not(old['parameters']or old['guards'])
# Source original P is literally bound to the supplied C2 witness, not its display name.
CW=load(H/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
canon_pool={}
def signature(c,j):
 @lru_cache(None)
 def go(i):
  t=c['terms'][i];key=tuple(t)if t[0]in('NUM','VAR')else(t[0],go(t[1]),go(t[2]))
  if key not in canon_pool:canon_pool[key]=len(canon_pool)
  return canon_pool[key]
 return go(j)
assert signature(O,O['definitions']['OriginalP7415'])==signature(CW,7415)
cycle=lambda n:n+1 if 22<=n<64 else(22 if n==64 else n)
assert {cycle(n)for n in range(22,65)}==set(range(22,65))and cycle(0)==0 and cycle(1)==1
parents={s['name']:s for s in P['templates']};pt=P['terms'];ot=O['terms'];roles={}
def param_roles(sc):
 seen=set();out=defaultdict(set)
 def walk(j,kind):
  if(j,kind)in seen:return
  seen.add((j,kind));t=pt[j]
  if t[0]=='VAR':out[j].add(kind);return
  if t[0]=='NUM':assert kind=='label'or t[1]==1;return
  assert kind=='formula';child={'I':('formula','formula'),'Q':('label','formula'),'R':('label','label'),'E':('label','label')}[t[0]]
  walk(t[1],child[0]);walk(t[2],child[1])
 walk(sc['output'],'formula');assert set(out)==set(sc['parameters'])and all(len(v)==1 for v in out.values())
 return tuple(next(iter(out[p]))for p in sc['parameters'])
for row in old['proof']:
 if row['rule']=='CALL':
  name=row['args'][0]
  if name not in roles:roles[name]=param_roles(parents[name])
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
def check(c,native=True):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['original_outer_certificate_sha256']==OP and c['label_cycle']=={'first':22,'last':64,'last_maps_to':22}
 assert c['source_pin']==O['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert len(c['templates'])==98 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 tt=c['terms'];lookup={tuple(t):i for i,t in enumerate(tt)};assert len(lookup)==len(tt)and len(tt)<50000
 changed=set();formula_numbers=set();visited=set()
 @lru_cache(None)
 def tr(j,kind):
  t=ot[j];visited.add((j,kind))
  if kind=='label':
   assert t[0]=='NUM'and type(t[1])is int
   if cycle(t[1])!=t[1]:changed.add((t[1],cycle(t[1])))
   return lookup['NUM',cycle(t[1])]
  assert kind=='formula'
  if t[0]=='NUM':assert t[1]==1;formula_numbers.add(t[1]);return lookup['NUM',1]
  assert t[0]in('I','Q','R','E')
  a,b={'I':('formula','formula'),'Q':('label','formula'),'R':('label','label'),'E':('label','label')}[t[0]]
  return lookup[t[0],tr(t[1],a),tr(t[2],b)]
 nr=c['templates'][-1];exp=copy.deepcopy(old);exp['name']='c3CyclePBothOuter17_20To25_26';exp['output']=tr(old['output'],'formula');exp['disequalities']=[[tr(j,'label')for j in pair]for pair in old['disequalities']]
 counts=Counter();call_metadata=0
 for rr,ro in zip(exp['proof'],old['proof']):
  k=ro['rule'];a=ro['args'];counts[k]+=1;rr['formula']=tr(ro['formula'],'formula')
  if k=='MP':rr['args']=copy.deepcopy(a)
  elif k=='GEN':rr['args']=[tr(a[0],'label'),a[1]]
  elif k=='SYM':rr['args']=[tr(j,'label')for j in a]
  else:
   assert k=='CALL'and a[0]in roles and len(a[1])==len(roles[a[0]])
   rr['args']=[a[0],[tr(j,kind)for j,kind in zip(a[1],roles[a[0]])],copy.deepcopy(a[2])];call_metadata+=1
 assert nr==exp and c['roots']==[exp['name']]and nr['endpoint']==18323
 assert c['definitions']=={k:tr(j,'formula')for k,j in O['definitions'].items()}
 for a,b in nr['disequalities']:assert tt[a][0]==tt[b][0]=='NUM'and tt[a][1]!=tt[b][1]
 assert formula_numbers=={1}and counts=={'CALL':5484,'GEN':3588,'MP':9250,'SYM':2}
 assert changed=={(i,i+1)for i in range(22,31)}
 @lru_cache(None)
 def fv(j):
  t=tt[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]in('R','E'):return frozenset(tt[k][1]for k in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q';return fv(t[2])-{tt[t[1]][1]}
 assert fv(nr['output'])=={1,23}
 def outer(j,labels):
  for v in labels:
   assert tt[j][0]=='Q'and tt[tt[j][1]]==['NUM',v];j=tt[j][2];assert tt[j][0]=='I';j=tt[j][2]
  return j
 outer(c['definitions']['OriginalP7415'],(17,20));outer(c['definitions']['OuterAlignedOldP24_25'],(25,26))
 assert tt[nr['output']]==['I',c['definitions']['OriginalP7415'],c['definitions']['OuterAlignedOldP24_25']]
 if native:
  dn,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0)
 else:dn={}
 return{'templates_replayed':len(dn),'rows_reconstructed':len(nr['proof']),'guards':len(nr['disequalities']),'rule_counts':dict(counts),'CALL_metadata_preserved':call_metadata,'changed_label_values':sorted(changed),'formula_numbers_fixed':sorted(formula_numbers),'free_labels':[1,23],'typed_term_visits':len(visited)}
result=check(C)
# Recompute the two principal alpha endpoints using an independent capture-safe syntax walk.
ts=copy.deepcopy(C['terms']);pool={tuple(t):i for i,t in enumerate(ts)}
def mk(k,*a):
 t=(k,*a)
 if t not in pool:assert len(ts)<50000;pool[t]=len(ts);ts.append(list(t))
 return pool[t]
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);QQ=lambda n,a:mk('Q',N(n),a)
@lru_cache(None)
def free(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]in('R','E'):return frozenset(ts[k][1]for k in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 assert t[0]=='Q';return free(t[2])-{ts[t[1]][1]}
@lru_cache(None)
def labs(j):
 t=ts[j]
 if t[0]=='NUM':return frozenset()
 if t[0]in('R','E'):return frozenset(ts[k][1]for k in t[1:])
 if t[0]=='I':return labs(t[1])|labs(t[2])
 assert t[0]=='Q';return labs(t[2])|{ts[t[1]][1]}
captures=[]
@lru_cache(None)
def sub(j,x,y):
 if x==y or x not in free(j):return j
 t=ts[j]
 if t[0]in('R','E'):return mk(t[0],*[N(y if ts[v][1]==x else ts[v][1])for v in t[1:]])
 if t[0]=='I':return I(sub(t[1],x,y),sub(t[2],x,y))
 assert t[0]=='Q';z=ts[t[1]][1];b=t[2]
 if z==x:return j
 if z==y:
  w=1+max(labs(b)|{x,y});captures.append([z,w]);b=sub(b,z,w);z=w
 return QQ(z,sub(b,x,y))
d=C['definitions'];orig=d['OriginalP7415'];assert ts[orig][0]=='Q'and ts[ts[orig][1]]==['NUM',17]
first=QQ(25,sub(ts[orig][2],17,25));assert first==d['FirstOuter24P']
head=ts[first][2];assert ts[head][0]=='I';domain,inner=ts[head][1:];assert ts[inner][0]=='Q'and ts[ts[inner][1]]==['NUM',20]
aligned=QQ(25,I(domain,QQ(26,sub(ts[inner][2],20,26))));assert aligned==d['OuterAlignedOldP24_25']
assert [25,101]in captures
negative=[]
def reject(name,edit,native=False):
 bad=copy.deepcopy(C);edit(bad)
 try:replay(bad)if native else check(bad,False)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('accepted bad cycle',name))
reject('wrong source proof pin',lambda c:c.__setitem__('original_outer_certificate_sha256','0'*64))
reject('different cycle boundary',lambda c:c['label_cycle'].__setitem__('last',63))
reject('changed generic parent',lambda c:c['templates'][0].__setitem__('output',0))
reject('bare output conclusion',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['OuterAlignedOldP24_25']))
reject('changed definition source',lambda c:c['definitions'].__setitem__('OriginalP7415',c['definitions']['OuterAlignedOldP24_25']))
def mpbad(c):
 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('structural MP reference changed',mpbad)
def genbad(c):
 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN');r['args'][0]=r['args'][1]
reject('GEN reference treated as label',genbad)
def metabad(c):next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL')['args'][2].append([0,0])
reject('CALL witness metadata changed',metabad)
def argbad(c):
 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and any(m=='label'for m in roles[r['args'][0]]));k=roles[r['args'][0]].index('label');r['args'][1][k]=pool['NUM',1]
reject('typed label actual not permuted',argbad)
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
for j in(0,15,30,45,60,75,90,105,120):reject('required native guard removed '+str(j),lambda c,j=j:c['templates'][-1]['disequalities'].pop(j),True)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C3_CYCLE_P_OUTER_PASS','certificate_sha256':CP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'original_outer_sha256':OP,'parent97_sha256':PP,'native_reader_sha256':RP,'reconstruction':result,'capture_safe_source_recomputation':{'first_binder':[17,25],'second_binder':[20,26],'captures':captures,'all_endpoints_literal':True},'CALL_parameter_roles':{k:list(v)for k,v in roles.items()},'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'One exact finite reconstructed P outer proof at free23. No old-C3 antecedent equality, canonicalP5042, P0 conversion, complete P/U or C3 claim.'}
out=H/'c3-cycle-p-outer-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='CALL_parameter_roles'},indent=2))
