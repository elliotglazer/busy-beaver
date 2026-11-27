"""Standalone symbolic checker for native-atom-alpha-certificate.json."""
from pathlib import Path
import json,hashlib,copy
from datetime import datetime,timezone
H=Path(__file__).resolve().parent;ROOT=H.parents[2]
path=H/'native-atom-alpha-certificate.json';raw=path.read_bytes();cert=json.loads(raw)
source_sha='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
records=json.loads((ROOT/'lanes/q-machine/viable-alternative/cadj-ER-final-matrix-price.json').read_text())
source=next(r['formula'] for r in records if r['source_sha256']==source_sha)

def check(c):
 terms=c['terms'];ix={tuple(t):i for i,t in enumerate(terms)};assert len(ix)==len(terms)
 fv=[]
 for i,t in enumerate(terms):
  if t[0]=='VAR':assert len(t)==3;fv.append({i})
  elif t[0]=='NUM':assert len(t)==2 and isinstance(t[1],int) and t[1]>=0;fv.append(set())
  else:
   assert t[0] in ('I','Q','R','E') and len(t)==3 and all(isinstance(v,int) and 0<=v<i for v in t[1:])
   fv.append(fv[t[1]]|fv[t[2]])
 def ctor(k,*a):return ix[(k,*a)]
 def I(a,b):return ctor('I',a,b)
 def Q(x,a):return ctor('Q',x,a)
 def R(a,b):return ctor('R',a,b)
 def E(a,b):return ctor('E',a,b)
 F=ctor('NUM',1)
 def N(a):return I(a,F)
 def EX(x,a):return N(Q(x,N(a)))
 def eval_ast(ast,env):
  if isinstance(ast,str):return F if ast=='F' else env[ast]
  k,a,b=ast;return ctor(k,eval_ast(a,env),eval_ast(b,env))
 def subst(t,m):
  if t in m:return m[t]
  k,*a=terms[t]
  return ctor(k,subst(a[0],m),subst(a[1],m)) if k in ('I','Q','R','E') else t
 def descend(t,p):
  for ch in p:
   assert ch in ('L','R') and terms[t][0]=='I';t=terms[t][1 if ch=='L' else 2]
  return t
 def le(u,a,w,guards):
  if w[0]=='path':assert len(w)==2 and descend(a,w[1])==u
  else:
   assert w[0]=='guard' and len(w)==4 and 0<=w[1]<len(guards)
   v,z=guards[w[1]];assert descend(v,w[2])==u and descend(a,w[3])==z
 def neq(a,b,guards):return a!=b and any((a==u and b==v)or(a==v and b==u) for u,v in guards)
 done={};counts={}
 for s in c['templates']:
  name=s['name'];assert name not in done
  params=s['parameters'];assert len(params)==len(set(params)) and all(terms[t][0]=='VAR' for t in params)
  scope=set(params);guards=s['guards'];ne=s.get('disequalities',[])
  for a,b in guards+ne:assert fv[a]|fv[b]<=scope
  assert fv[s['output']]<=scope
  vals=[]
  for j,r in enumerate(s['proof']):
   k=r['rule'];a=r['args'];counts[k]=counts.get(k,0)+1
   assert fv[r['formula']]<=scope
   if k=='CALL':
    callee,args,ws=a;old=done[callee];assert len(args)==len(old['parameters']) and len(ws)==len(old['guards'])
    assert all(fv[t]<=scope for t in args)
    m=dict(zip(old['parameters'],args))
    for (u,v),w in zip(old['guards'],ws):le(subst(u,m),subst(v,m),w,guards)
    for u,v in old.get('disequalities',[]):assert neq(subst(u,m),subst(v,m),ne)
    out=subst(old['output'],m)
   elif k=='MP':
    p,q=a;assert 0<=p<j and 0<=q<j;z=terms[vals[p]];assert z[0]=='I' and z[1]==vals[q];out=z[2]
   elif k=='GEN':
    x,p=a;assert fv[x]<=scope and 0<=p<j;out=Q(x,vals[p])
   else:
    assert k in ('R8','H1','H2','H4','H5','H6','SYM','GATE')
    ts=a[:4] if k=='R8' else a
    assert all(fv[t]<=scope for t in ts)
    if k=='R8':
     aa,bb,cc,u,w=a;le(u,aa,w,guards);out=I(I(I(cc,u),aa),I(I(aa,cc),I(bb,cc)))
    elif k=='H1':x,A=a;out=I(EX(x,Q(x,A)),A)
    elif k=='H2':x,y,A=a;out=I(Q(x,Q(y,A)),Q(y,Q(x,A)))
    elif k=='H4':x,y,z=a;out=I(E(x,y),I(R(z,x),R(z,y)))
    elif k=='H5':x,y=a;out=EX(x,E(y,x))
    elif k=='H6':x,A,B=a;out=I(Q(x,A),I(Q(x,I(A,B)),Q(x,B)))
    elif k=='SYM':x,y=a;out=I(E(x,y),E(y,x))
    elif k=='GATE':
     x,y,z=a;assert neq(z,x,ne) and neq(z,y,ne)
     theory=eval_ast(source,{'a':x,'b':y})
     ev=I(E(x,y),Q(z,E(x,y)));mv=I(R(x,y),Q(z,R(x,y)))
     out=N(I(ev,I(mv,N(theory))))
    else:raise AssertionError(('unknown rule',k))
   assert out==r['formula'];vals.append(out)
  assert 0<=s['endpoint']<len(vals) and vals[s['endpoint']]==s['output'];done[name]=s
 for name in c['roots']:
  s=done[name];a,x,y=s['parameters'];assert s['guards']==[]
  assert {frozenset(p) for p in s['disequalities']}=={frozenset(p) for p in ((a,x),(a,y),(x,y))}
  want=I(Q(x,R(a,x)),Q(y,R(a,y))) if name.endswith('Forward') else I(Q(y,R(a,y)),Q(x,R(a,x)))
  assert s['output']==want
 return counts
counts=check(cert)
negative=0
for mode in ('drop_freshness','unknown_subst','reverse_mp','fake_witness','fake_gate','future_gen'):
 bad=copy.deepcopy(cert);s=bad['templates'][-1]
 if mode=='drop_freshness':s['disequalities']=[]
 elif mode=='unknown_subst':s['proof'][0]['rule']='SUBST'
 elif mode=='reverse_mp':
  r=next(r for r in s['proof'] if r['rule']=='MP');r['args']=r['args'][::-1]
 elif mode=='fake_witness':
  r=next(r for r in s['proof'] if r['rule']=='H5');r['args']=r['args'][::-1]
 elif mode=='fake_gate':
  r=next(r for r in s['proof'] if r['rule']=='GATE');r['formula']=s['output']
 else:
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='GEN');r['args'][1]=j
 try:check(bad)
 except(AssertionError,KeyError,IndexError):negative+=1
 else:raise AssertionError(('mutation accepted',mode))
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_MEMBERSHIP_ATOM_ALPHA_PASS','certificate_sha256':hashlib.sha256(raw).hexdigest(),'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_sha256':source_sha,'rule_counts':counts,'negative_controls':negative,'roots':cert['roots'],'scope':'Closed finite native proof templates with explicit a,x,y pairwise inequality; exact Q219 gate matrix checked from the source-price artifact. Not a kernel or literal command proof.'}
(H/'native-atom-alpha-check.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8');print(json.dumps(out))