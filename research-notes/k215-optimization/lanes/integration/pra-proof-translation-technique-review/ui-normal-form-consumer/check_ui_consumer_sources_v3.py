from pathlib import Path
import argparse, copy, hashlib, json, time
ROOT=Path(__file__).resolve().parents[4]
HERE=Path(__file__).resolve().parent
PINS={
 'base97':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'old94':('lanes/k-schema/viable-alternative/native-universal-instance-certificate.json','60c661f57b84b289be289f932c9fb5e048a7fbf60d1f2eb447767b028f569c03'),
 'helper':('lanes/integration/pra-proof-translation-technique-review/pra-positive-vta-corollary.txt','d3792cfe61e1ff759078d713df5ba9e6b6dd327c1d3e4b9002304761d6f8fe9b'),
 'append':('lanes/integration/pra-proof-translation-technique-review/fixed-library-instantiation-append-lemma.txt','493e289904945ec4a99e45cdc6b18d8a8c3ee3496d8efa8d66374983ac65a36d'),
 'sb':('lanes/k-schema/viable-alternative/source-substitution-neighborhood-binding-proof.txt','42903c7300f6ab5f530f078d4d520233d92d3fdd9b96f219e55bc4af2e5fa9ff'),
 'ui':('lanes/k-schema/viable-alternative/uniform-universal-instantiation.txt','7ee8b7856e885ae8d6f8252f5a97a6d72e80a3a50b4fb2e12dc90faf7743a95c'),
 'current':('lanes/k-schema/viable-alternative/uniform-ui-current-label-addendum.txt','fbb1b739fbd142dc60ed2f6532185545426216b3e13ec5d2f60626ab4a4446ae'),
}
class Pool:
 def __init__(self):self.nodes=[];self.ids={}
 def node(self,*n):
  n=tuple(n)
  if n not in self.ids:self.ids[n]=len(self.nodes);self.nodes.append(n)
  return self.ids[n]
 def I(self,a,b):return self.node('I',a,b)
 def Q(self,x,a):return self.node('Q',x,a)
 def E(self,x,y):return self.node('E',x,y)
 def N(self,a):return self.I(a,self.node('NUM',1))
 def Ex(self,x,a):return self.N(self.Q(x,self.N(a)))
 def imp(self,*xs):
  r=xs[-1]
  for a in reversed(xs[:-1]):r=self.I(a,r)
  return r

def import_term(pool,lib,i,env,memo):
 if i in env:return env[i]
 if i in memo:return memo[i]
 n=lib['terms'][i]
 assert n[0]!='VAR',('unscoped VAR',i)
 if n[0]=='NUM':r=pool.node(*n)
 else:
  assert n[0] in ('I','Q','R','E') and len(n)==3
  assert all(type(k) is int and 0<=k<i for k in n[1:])
  r=pool.node(n[0],*(import_term(pool,lib,k,env,memo) for k in n[1:]))
 memo[i]=r;return r

def signature(pool,lib,t):
 env={v:pool.node('P',i) for i,v in enumerate(t['parameters'])};m={}
 return (len(env),import_term(pool,lib,t['output'],env,m),
 tuple(tuple(import_term(pool,lib,x,env,m) for x in pair) for pair in t['guards']),
 tuple(tuple(import_term(pool,lib,x,env,m) for x in pair) for pair in t.get('disequalities',[])))

def check_extras(base,old,extras):
 pool=Pool();basis={t['name']:(base,t) for t in base['templates']};oldnames={t['name']:t for t in old['templates']}
 names=[];rows=0;calls=set();interfaces=[]
 for t in extras:
  assert t['name'] not in basis
  assert not t['guards'] and not t.get('disequalities',[])
  env={v:pool.node('P',i) for i,v in enumerate(t['parameters'])};memo={}
  imp=lambda i:import_term(pool,old,i,env,memo)
  out=[]
  for j,r in enumerate(t['proof']):
   rule=r['rule'];a=r['args'];f=imp(r['formula'])
   if rule=='CALL':
    name,ids,guards=a;assert not guards
    lib,callee=basis[name]
    assert signature(pool,old,oldnames[name])==signature(pool,lib,callee)
    assert not callee['guards'] and not callee.get('disequalities',[])
    assert len(ids)==len(callee['parameters'])
    ev=dict(zip(callee['parameters'],map(imp,ids)))
    expected=import_term(pool,lib,callee['output'],ev,{})
    calls.add(name)
   elif rule=='MP':
    major,minor=a;assert 0<=major<j and 0<=minor<j
    assert out[major]==pool.I(out[minor],f);expected=f
   elif rule=='GEN':
    v,pr=a;assert 0<=pr<j;expected=pool.Q(imp(v),out[pr])
   elif rule=='H1':
    x,b=map(imp,a);expected=pool.I(pool.Ex(x,pool.Q(x,b)),b)
   elif rule=='H5':
    x,y=map(imp,a);expected=pool.Ex(x,pool.E(y,x))
   elif rule=='H6':
    x,b,c=map(imp,a);expected=pool.imp(pool.Q(x,b),pool.Q(x,pool.I(b,c)),pool.Q(x,c))
   else:raise AssertionError(('unsupported/direct gate',rule))
   assert expected==f,(t['name'],j,rule)
   out.append(f)
  assert 0<=t['endpoint']<len(out) and out[t['endpoint']]==imp(t['output'])
  x,b=(env[i] for i in t['parameters'])
  expected=pool.I(pool.Q(x,b),pool.Ex(x,b)) if t['name']=='universalSeriality' else pool.I(pool.I(pool.Q(x,b),pool.Q(x,pool.Q(x,b))),pool.I(pool.Q(x,b),b))
  assert imp(t['output'])==expected
  names.append(t['name']);rows+=len(out);basis[t['name']]=(old,t)
 return {'added_templates':names,'rows_checked':rows,'actual_called_interfaces':sorted(calls),'symbolic_pool_nodes':len(pool.nodes),'source_base_assumption':'Check218(base97); no full base replay in this bounded source check','new_direct_rules':sorted(set(r['rule'] for t in extras for r in t['proof']))}

F=('F',)
def labs(a):
 if a[0]=='F':return set()
 if a[0] in ('R','Eq'):return set(a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 return {a[1]}|labs(a[2])
def fv(a):
 if a[0]=='F':return set()
 if a[0] in ('R','Eq'):return set(a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 return fv(a[2])-{a[1]}
def sub(a,x,y):
 if x==y or x not in fv(a):return a
 if a[0] in ('R','Eq'):return (a[0],*(y if v==x else v for v in a[1:]))
 if a[0]=='I':return ('I',sub(a[1],x,y),sub(a[2],x,y))
 if a[0]=='Q':
  z,b=a[1:]
  if z==x:return a
  if z==y:
   w=max(labs(b)|{x,y})+1;return ('Q',w,sub(sub(b,z,w),x,y))
  return ('Q',z,sub(b,x,y))
 return a

def I(a,b):return ('I',a,b)
def N(a):return I(a,F)
def And(a,b):return N(I(a,N(b)))
def Iff(a,b):return And(I(a,b),I(b,a))
def expand(a,q):
 if a[0] in ('F','R'):return a
 if a[0]=='Eq':
  x,y=a[1:]
  return And(('Q',q,Iff(('R',x,q),('R',y,q))),('Q',q,Iff(('R',q,x),('R',q,y))))
 if a[0]=='I':return I(expand(a[1],q),expand(a[2],q))
 return ('Q',a[1],expand(a[2],q))
def nf(a,h,d=0):
 if a[0] in ('F','R'):return a
 if a[0]=='I':return I(nf(a[1],h,d),nf(a[2],h,d))
 z,b=a[1:];w=h+d;assert w not in labs(b)
 return ('Q',w,nf(sub(b,z,w),h,d+1))
def db(a,stack=()):
 def operand(v):return ('B',stack.index(v)) if v in stack else ('V',v)
 if a[0]=='F':return a
 if a[0] in ('R','Eq'):return (a[0],*(operand(v) for v in a[1:]))
 if a[0]=='I':return ('I',db(a[1],stack),db(a[2],stack))
 return ('Q',db(a[2],(a[1],)+stack))

def main():
 start=time.perf_counter();inputs={};data={}
 for key,(fn,pin) in PINS.items():
  raw=(ROOT/fn).read_bytes();sha=hashlib.sha256(raw).hexdigest();assert sha==pin,(key,sha)
  assert len(raw)<3*1024*1024;inputs[key]={'path':fn,'sha256':sha,'bytes':len(raw)}
  if key in ('base97','old94'):data[key]=json.loads(raw)
 base,old=data['base97'],data['old94'];assert len(base['terms'])<50000 and len(old['terms'])<50000
 extras=old['templates'][-2:];r=check_extras(base,old,extras)
 negative=[]
 def reject(name,mutation):
  es=copy.deepcopy(extras);mutation(es)
  try:check_extras(base,old,es)
  except (AssertionError,KeyError,ValueError,IndexError):negative.append(name);return
  raise AssertionError('accepted corruption '+name)
 reject('wrong seriality output',lambda es:es[0].__setitem__('output',es[0]['parameters'][1]))
 reject('missing self-instance vacuity',lambda es:es[1].__setitem__('output',es[1]['parameters'][1]))
 def mutate_gen(es):
  for i,row in enumerate(es[0]['proof']):
   if row['rule']=='GEN':row['args'][1]=i;return
 reject('forward GEN',mutate_gen)
 def mutate_h5(es):
  for row in es[0]['proof']:
   if row['rule']=='H5':row['args'][1]=es[0]['parameters'][1];return
 reject('wrong H5 operand',mutate_h5)
 reject('old GATE shortcut',lambda es:es[0]['proof'][0].__setitem__('rule','GATE'))
 reject('open HYP row',lambda es:es[0]['proof'][0].__setitem__('rule','HYP'))
 reject('guard smuggling',lambda es:es[0]['guards'].append(es[0]['parameters']))
 reject('wrong MP reference',lambda es:es[0]['proof'][5]['args'].__setitem__(0,0))
 samples=[F,('R',1,2),('Eq',1,2),('Q',1,('Eq',1,2)),('Q',2,('Eq',1,2)),('Q',2,('Q',2,('Eq',1,2))),('Q',2,I(('Eq',1,2),('Q',1,('R',1,3)))),I(('Q',2,('Eq',1,2)),('Q',2,('R',2,1)))]
 checks=0
 for a in samples:
  for x,y in [(1,1),(1,2),(2,1),(1,3),(3,2)]:
   b=sub(a,x,y);q=max(labs(a)|labs(b)|{x,y})+1;c=sub(expand(a,q),x,y);d=expand(b,q);h=max(labs(c)|labs(d)|{1})+1
   assert db(c)==db(d);assert nf(c,h)==nf(d,h);assert db(nf(c,h))==db(c);assert fv(nf(c,h))==fv(c);checks+=1
 bad=('Q',2,('Eq',1,2));b=sub(bad,1,2);q=3
 assert q in labs(b) and db(sub(expand(bad,q),1,2))!=db(expand(b,q));negative.append('input-only probe freshness')
 try:nf(('Q',1,('R',1,2)),2)
 except AssertionError:negative.append('capturing normalizer base')
 else:raise AssertionError('capturing base accepted')
 assert 1 in fv(('R',1,2)) and 1 not in fv(('Q',1,('R',1,2)));negative.append('same-variable body-vacuity shortcut')
 assert time.perf_counter()-start<10
 result={'status':'BOUNDED_ADDED_ROW_REBASE_AND_SYNTAX_CHECKS_PASS','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'inputs':inputs,'rebase':r,'syntax_cases':checks,'negative_controls':negative,'scope':'Only121 added finite rows and small syntax examples. No base-library replay, packet numeral generation, normalizer execution on giant inputs, or kernel proof. Universal proof remains in companion source note.','seconds':time.perf_counter()-start}
 ap=argparse.ArgumentParser();ap.add_argument('--receipt');args=ap.parse_args()
 if args.receipt:
  path=HERE/args.receipt;assert path.parent.resolve()==HERE
  with path.open('x',encoding='utf-8') as f:json.dump(result,f,indent=2);f.write('\n')
  print('receipt',hashlib.sha256(path.read_bytes()).hexdigest(),path.stat().st_size)
 print(json.dumps({'status':result['status'],'rebase':r,'syntax_cases':checks,'negatives':len(negative),'seconds':result['seconds'],'script_sha256':result['script_sha256']}))
if __name__=='__main__':main()
