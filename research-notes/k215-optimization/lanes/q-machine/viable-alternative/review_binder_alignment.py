"""Independent compact replay of the four Q218 binder-alignment roots."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json, hashlib, copy, datetime
HERE=Path(__file__).resolve().parent
L=HERE.parents[2]/'lanes/logical-basis/bb195-metatheory'
BASEPIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
PIN='913f12a785209fec270615c557c19486a5d72edf1a04734d6654f463a3e04708'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def read(p,pin):
 assert sha(p)==pin
 return json.loads(p.read_text(encoding='utf-8'))
BASE=read(L/'native-r-only-library-q218.json',BASEPIN)
CERT=read(L/'native-complement-domain-binder-alignment-certificate.json',PIN)
NAMES=['complementBinderAlignment','complementBinderAlignmentReverse','domainBinderAlignment','domainBinderAlignmentReverse']

def check(c):
 assert c['parent_certificate_sha256']==BASEPIN
 assert c['source_pin']==BASE['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert c['terms'][:len(BASE['terms'])]==BASE['terms']
 assert c['templates'][:95]==BASE['templates'] and len(c['templates'])==99
 assert c['roots']==NAMES
 ts=c['terms']; pool={tuple(t):i for i,t in enumerate(ts)}
 assert len(pool)==len(ts)
 support=[]
 for i,t in enumerate(ts):
  if t[0]=='VAR':
   assert len(t)==3 and all(isinstance(z,str)for z in t[1:]);support.append({i})
  elif t[0]=='NUM':
   assert len(t)==2 and type(t[1])is int and t[1]>=0;support.append(set())
  else:
   assert t[0]in('I','Q','R','E')and len(t)==3
   assert all(type(j)is int and 0<=j<i for j in t[1:])
   support.append(support[t[1]]|support[t[2]])
 def con(k,a,b):return pool[k,a,b]
 I=lambda a,b:con('I',a,b)
 Q=lambda a,b:con('Q',a,b)
 R=lambda a,b:con('R',a,b)
 F=pool['NUM',1]
 N=lambda a:I(a,F)
 AND=lambda a,b:N(I(a,N(b)))
 @lru_cache(None)
 def subst(i,env):
  ds=dict(env)
  if i in ds:return ds[i]
  t=ts[i]
  return con(t[0],subst(t[1],env),subst(t[2],env))if t[0]in('I','Q','R','E')else i
 known={s['name']:s for s in BASE['templates']}
 sizes={};depths={}
 # Dependency sizes only; accepted prefix proof is deliberately not re-audited.
 for s in BASE['templates']:
  ss=[];dd=[]
  for row in s['proof']:
   op=row['rule'];a=row['args']
   if op=='CALL':z=sizes[a[0]];d=depths[a[0]]
   elif op=='MP':z=1+ss[a[0]]+ss[a[1]];d=1+max(dd[a[0]],dd[a[1]])
   elif op=='GEN':z=1+ss[a[1]];d=1+dd[a[1]]
   else:z=d=1
   ss.append(z);dd.append(d)
  sizes[s['name']]=ss[s['endpoint']];depths[s['name']]=dd[s['endpoint']]
 result={};allcounts=Counter()
 for ix,s in enumerate(c['templates'][95:]):
  assert s['name']==NAMES[ix] and s['name']not in known
  ps=s['parameters'];assert len(ps)==4 and len(set(ps))==4
  group='ComplementAlignment'if ix<2 else'DomainAlignment'
  labels=('a','c','s','t')if ix<2 else('d','x','s','t')
  assert [ts[p]for p in ps]==[['VAR',group,k]for k in labels]
  a,b,u,v=ps;ne=[[u,a],[u,b],[v,a],[v,b],[u,v]]
  assert s['guards']==[] and s['disequalities']==ne
  allowed={frozenset(p)for p in ne};scope=set(ps)
  def scoped(i):assert type(i)is int and 0<=i<len(ts)and support[i]<=scope
  def body(j):
   p=R(a,j);q=R(b,j)
   return AND(I(N(p),q),I(q,N(p)))if ix<2 else I(p,q)
  left=Q(u,body(u));right=Q(v,body(v))
  expected=I(left,right)if ix%2==0 else I(right,left)
  assert s['output']==expected
  vals=[];rs=[];rd=[];counts=Counter();calls=Counter();guards=[];gen=[]
  for j,row in enumerate(s['proof']):
   op=row['rule'];args=row['args'];counts[op]+=1;scoped(row['formula'])
   assert op in('CALL','MP','GEN')
   if op=='CALL':
    assert len(args)==3;name,actual,ws=args;assert name in known
    old=known[name];calls[name]+=1
    assert len(actual)==len(old['parameters'])and ws==[]and old['guards']==[]
    for t in actual:scoped(t)
    env=tuple(zip(old['parameters'],actual))
    for lo,hi in old.get('disequalities',[]):
     lo,hi=subst(lo,env),subst(hi,env)
     assert lo!=hi and frozenset((lo,hi))in allowed
     guards.append([j,name,lo,hi])
    out=subst(old['output'],env);sz=sizes[name];dep=depths[name]
   elif op=='MP':
    assert len(args)==2 and all(type(i)is int and 0<=i<j for i in args)
    major,minor=args;term=ts[vals[major]]
    assert term[0]=='I'and term[1]==vals[minor]
    out=term[2];sz=1+rs[major]+rs[minor];dep=1+max(rd[major],rd[minor])
   else:
    assert len(args)==2;label,prior=args;scoped(label)
    assert type(prior)is int and 0<=prior<j
    out=Q(label,vals[prior]);sz=1+rs[prior];dep=1+rd[prior]
    gen.append([j,label,prior])
   assert out==row['formula'],(s['name'],j,op)
   vals.append(out);rs.append(sz);rd.append(dep)
  end=s['endpoint'];assert type(end)is int and 0<=end<len(vals)and vals[end]==s['output']
  sizes[s['name']]=rs[end];depths[s['name']]=rd[end];known[s['name']]=s
  if ix%2:
   assert len(s['proof'])==1 and s['proof'][0]['args']==[NAMES[ix-1],[a,b,v,u],[]]
  allcounts.update(counts)
  result[s['name']]={'compact_rows':len(vals),'rule_counts':dict(counts),'calls':dict(calls),'guard_uses':guards,'GEN_rows':gen,'primitive_tree_nodes':rs[end],'proof_tree_depth':rd[end]}
 return {'roots':result,'new_rule_counts':dict(allcounts),'new_alias_rows':0}

def mutate(mode):
 c=copy.deepcopy(CERT);s=c['templates'][95]
 if mode.startswith('remove_guard_'):
  _,_,root,g=mode.split('_');c['templates'][95+int(root)]['disequalities'].pop(int(g))
 elif mode=='wrong_GEN_label':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=s['parameters'][0]
 elif mode=='future_GEN':
  j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='GEN');r['args'][1]=j
 elif mode=='future_MP':
  j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='negative_MP':next(r for r in s['proof']if r['rule']=='MP')['args'][0]=-1
 elif mode=='reverse_MP':next(r for r in s['proof']if r['rule']=='MP')['args'].reverse()
 elif mode=='recursive_CALL':s['proof'][0]['args'][0]=s['name']
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='new_ALIAS':s['proof'][0]['rule']='CODE_ALIAS_R00'
 elif mode=='wrong_root':s['output']=s['parameters'][0]
 elif mode=='foreign_actual':s['proof'][0]['args'][1][0]=BASE['templates'][0]['parameters'][0]
 elif mode=='change_parent':c['templates'][0]['output']=c['templates'][0]['parameters'][0]
 elif mode=='unswapped_reverse':
  s=c['templates'][96];s['proof'][0]['args'][1]=s['parameters'][:]
 elif mode=='wrong_transport_variance':
  r=next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]=='conditionalImplicationForward');r['args'][0]='conditionalImplicationReverse'
 else:raise AssertionError(mode)
 return c
if __name__=='__main__':
 out=check(CERT);negative=[]
 modes=[f'remove_guard_{i}_{j}'for i in range(4)for j in range(5)]+['wrong_GEN_label','future_GEN','future_MP','negative_MP','reverse_MP','recursive_CALL','open_HYP','new_ALIAS','wrong_root','foreign_actual','change_parent','unswapped_reverse','wrong_transport_variance']
 for mode in modes:
  try:check(mutate(mode))
  except(AssertionError,KeyError,IndexError,TypeError):negative.append(mode)
  else:raise AssertionError(('INVALID ACCEPTED',mode))
 out.update(status='PASS_EXACT_BINDER_ALIGNMENT_EXTENSION_REPLAY',utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),certificate_sha256=PIN,parent_sha256=BASEPIN,checker_sha256=sha(Path(__file__)),negative_controls=negative,scope='Four closed finite templates over accepted95. No existential assembly, numeric emitter, runtime or Lean theorem is certified.')
 p=HERE/'binder-alignment-independent-check.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({k:v for k,v in out.items()if k!='roots'},indent=2));print('receipt_sha256',sha(p))
 for name,r in out['roots'].items():print(name,r['compact_rows'],r['primitive_tree_nodes'],r['proof_tree_depth'])
