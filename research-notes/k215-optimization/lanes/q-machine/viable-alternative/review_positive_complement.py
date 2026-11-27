"""Independent exact-prefix replay of the two positive-complement templates."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json, hashlib, copy, datetime
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
L=ROOT/'lanes/logical-basis/bb195-metatheory'
BASEPIN='cde5a8d709a520ddc1ee6794328197f55c19a9a2155a2187766db241edafcbaf'
PIN='a6b45372c1d9a252d12f10410f3f2e5d47687852af5c5f0f18d0e4ece0984cb5'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def read(p,pin):
 assert sha(p)==pin
 return json.loads(p.read_text(encoding='utf-8'))
BASE=read(L/'native-as-domain-irreflexivity-certificate.json',BASEPIN)
CERT=read(L/'native-positive-complement-certificate.json',PIN)
NAMES=['nativeComplementMatrixTransport','nativePositiveComplementExists']

def check(c):
 assert c['parent_certificate_sha256']==BASEPIN
 assert c['source_pin']==BASE['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert c['terms'][:len(BASE['terms'])]==BASE['terms']
 assert c['templates'][:99]==BASE['templates'] and len(c['templates'])==101
 assert c['roots']==NAMES
 ts=c['terms']; pool={tuple(t):i for i,t in enumerate(ts)}
 assert len(pool)==len(ts)
 support=[]
 for i,t in enumerate(ts):
  if t[0]=='VAR':
   assert len(t)==3 and all(isinstance(z,str)for z in t[1:]); support.append({i})
  elif t[0]=='NUM':
   assert len(t)==2 and type(t[1])is int and t[1]>=0; support.append(set())
  else:
   assert t[0]in('I','Q','R','E')and len(t)==3
   assert all(type(j)is int and 0<=j<i for j in t[1:])
   support.append(support[t[1]]|support[t[2]])
 def con(k,a,b):return pool[k,a,b]
 I=lambda a,b:con('I',a,b)
 Q=lambda a,b:con('Q',a,b)
 R=lambda a,b:con('R',a,b)
 E=lambda a,b:con('E',a,b)
 F=pool['NUM',1];ZERO=pool['NUM',0]
 N=lambda a:I(a,F)
 EX=lambda x,a:N(Q(x,N(a)))
 AND=lambda a,b:N(I(a,N(b)))
 @lru_cache(None)
 def subst(i,env):
  ds=dict(env)
  if i in ds:return ds[i]
  t=ts[i]
  return con(t[0],subst(t[1],env),subst(t[2],env))if t[0]in('I','Q','R','E')else i
 known={s['name']:s for s in BASE['templates']}
 counts=Counter();calls=Counter();guards=[];gen=[];sizes={};depths={}
 # Size-only accounting for the accepted prefix; this is not a new prefix proof.
 for s in BASE['templates']:
  ss=[];dd=[]
  for j,row in enumerate(s['proof']):
   op=row['rule'];args=row['args']
   if op=='CALL':z=sizes[args[0]];d=depths[args[0]]
   elif op=='MP':z=1+ss[args[0]]+ss[args[1]];d=1+max(dd[args[0]],dd[args[1]])
   elif op=='GEN':z=1+ss[args[1]];d=1+dd[args[1]]
   elif op=='CODE_ALIAS_R00':z=ss[args[0]];d=dd[args[0]]
   else:z=d=1
   ss.append(z);dd.append(d)
  sizes[s['name']]=ss[s['endpoint']];depths[s['name']]=dd[s['endpoint']]
 for ix,s in enumerate(c['templates'][99:]):
  assert s['name']==NAMES[ix] and s['name']not in known
  ps=s['parameters'];assert len(ps)==1
  x=ps[0];assert ts[x]==['VAR','NativeComplement','x']
  assert s['guards']==[] and s['disequalities']==[[x,ZERO]]
  scope={x}
  def scoped(i):assert type(i)is int and 0<=i<len(ts)and support[i]<=scope
  z=E(x,x);u=R(x,x);p=R(x,u);r=R(z,u);e=E(u,x);q=I(p,e)
  M=AND(I(q,r),I(r,q));C=AND(I(N(p),r),I(r,N(p)))
  expected=I(M,C)if ix==0 else EX(z,Q(u,C))
  assert s['output']==expected
  vals=[];rs=[];rd=[]
  for j,row in enumerate(s['proof']):
   op=row['rule'];a=row['args'];counts[op]+=1;scoped(row['formula'])
   assert op in('CALL','MP','GEN','H1','H4')
   if op=='CALL':
    assert len(a)==3;name,actual,ws=a;assert name in known
    old=known[name];calls[name]+=1
    assert len(actual)==len(old['parameters']) and ws==[] and old['guards']==[]
    for t in actual:scoped(t)
    env=tuple(zip(old['parameters'],actual))
    for lo,hi in old.get('disequalities',[]):
     lo,hi=subst(lo,env),subst(hi,env)
     assert lo!=hi and {lo,hi}=={x,ZERO}
     guards.append([s['name'],j,name,lo,hi])
    out=subst(old['output'],env);sz=sizes[name];dep=depths[name]
   elif op=='MP':
    assert len(a)==2 and all(type(i)is int and 0<=i<j for i in a)
    major,minor=a;v=ts[vals[major]]
    assert v[0]=='I'and v[1]==vals[minor]
    out=v[2];sz=1+rs[major]+rs[minor];dep=1+max(rd[major],rd[minor])
   elif op=='GEN':
    assert len(a)==2;label,prior=a;scoped(label)
    assert type(prior)is int and 0<=prior<j
    out=Q(label,vals[prior]);sz=1+rs[prior];dep=1+rd[prior]
    gen.append([s['name'],j,label,prior])
   else:
    for t in a:scoped(t)
    if op=='H1':assert len(a)==2;xx,A=a;out=I(EX(xx,Q(xx,A)),A)
    else:assert len(a)==3;xx,yy,zz=a;out=I(E(xx,yy),I(R(zz,xx),R(zz,yy)))
    sz=dep=1
   assert out==row['formula'],(s['name'],j,op)
   vals.append(out);rs.append(sz);rd.append(dep)
  end=s['endpoint'];assert type(end)is int and 0<=end<len(vals)and vals[end]==s['output']
  sizes[s['name']]=rs[end];depths[s['name']]=rd[end];known[s['name']]=s
 # Exactly two closed GENs in the existential root, first u and then z.
 assert [(a,b)for _,_,a,b in gen]==[(R(x,x),407),(E(x,x),417)]
 # Formula positions are R-only. Label arithmetic may contain constructor E.
 def form_r_only(t):
  if t==F:return True
  tag,*a=ts[t]
  if tag=='R':return True
  if tag=='I':return form_r_only(a[0])and form_r_only(a[1])
  if tag=='Q':return form_r_only(a[1])
  return False
 assert form_r_only(C)and form_r_only(EX(z,Q(u,C)))
 return {'new_rule_counts':dict(counts),'called_templates':dict(calls),
  'checked_numerical_guard_uses':guards,'GEN_rows':gen,
  'roots':{n:{'compact_rows':len(known[n]['proof']),'primitive_tree_nodes':sizes[n],'tree_depth':depths[n]}for n in NAMES},
  'primitive_R_only_endpoint':True,'new_alias_rows':0}

def bad(mode):
 c=copy.deepcopy(CERT);s=c['templates'][-1]
 if mode=='missing_nonzero':s['disequalities']=[]
 elif mode=='wrong_H4_order':
  r=next(r for r in s['proof']if r['rule']=='H4');r['args'][0],r['args'][1]=r['args'][1],r['args'][0]
 elif mode=='wrong_GEN_label':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=s['parameters'][0]
 elif mode=='future_GEN':
  j,r=next((i,r)for i,r in enumerate(s['proof'])if r['rule']=='GEN');r['args'][1]=j
 elif mode=='future_MP':
  j,r=next((i,r)for i,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='negative_MP':next(r for r in s['proof']if r['rule']=='MP')['args'][0]=-1
 elif mode=='reverse_MP':next(r for r in s['proof']if r['rule']=='MP')['args'].reverse()
 elif mode=='recursive_CALL':next(r for r in s['proof']if r['rule']=='CALL')['args'][0]=s['name']
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='new_ALIAS':s['proof'][0]['rule']='CODE_ALIAS_R00'
 elif mode=='wrong_root':s['output']=s['parameters'][0]
 elif mode=='foreign_CALL_actual':next(r for r in s['proof']if r['rule']=='CALL')['args'][1][0]=BASE['templates'][0]['parameters'][0]
 elif mode=='change_parent':c['templates'][0]['output']=c['templates'][0]['parameters'][0]
 else:raise AssertionError(mode)
 return c
if __name__=='__main__':
 out=check(CERT);neg=[]
 for mode in ['missing_nonzero','wrong_H4_order','wrong_GEN_label','future_GEN','future_MP','negative_MP','reverse_MP','recursive_CALL','open_HYP','new_ALIAS','wrong_root','foreign_CALL_actual','change_parent']:
  try:check(bad(mode))
  except(AssertionError,KeyError,IndexError,TypeError):neg.append(mode)
  else:raise AssertionError(('INVALID ACCEPTED',mode))
 out.update(status='PASS_EXACT_COMPLEMENT_EXTENSION_REPLAY',utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),certificate_sha256=PIN,parent_sha256=BASEPIN,checker_sha256=sha(Path(__file__)),negative_controls=neg,
  scope='Accepted99 prefix reused; two new closed native templates independently replayed. Exact R00 erasure inherited, not yet integrated in numeric emitter. No kernel or full AS/Q compiler claim.')
 p=HERE/'positive-complement-independent-check.json'
 p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
 print(json.dumps(out,indent=2));print('receipt_sha256',sha(p))