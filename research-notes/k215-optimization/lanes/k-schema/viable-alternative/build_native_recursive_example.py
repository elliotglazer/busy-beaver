"""First concrete positive R-only V/T/Alpha driver; compact DAG output only."""
from pathlib import Path
from functools import lru_cache,wraps
from datetime import datetime,timezone
from collections import Counter
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=HERE/'native-r-only-local-library.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
def numeral(n):
 assert type(n)is int and n>0
 return T('NUM',n)
@lru_cache(None)
def labs(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 assert a[0]=='Q';return labs(a[2])|{a[1]}
@lru_cache(None)
def fv(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 assert a[0]=='Q';return fv(a[2])-{a[1]}
@lru_cache(None)
def ht(a):
 if a[0]in('F','R'):return 0
 if a[0]=='I':return 1+max(ht(a[1]),ht(a[2]))
 assert a[0]=='Q';return 1+ht(a[2])
@lru_cache(None)
def subst(a,x,y):
 if x==y or a[0]=='F':return a
 if a[0]=='R':return ('R',*(y if v==x else v for v in a[1:]))
 if a[0]=='I':return ('I',subst(a[1],x,y),subst(a[2],x,y))
 z,b=a[1:]
 if z==x or x not in fv(b):return a
 if z!=y:return ('Q',z,subst(b,x,y))
 w=1+max({x,y}|set(labs(b)))
 return ('Q',w,subst(subst(b,y,w),x,y))
@lru_cache(None)
def enc(a):
 if a[0]=='F':return F
 if a[0]=='R':return R(numeral(a[1]),numeral(a[2]))
 if a[0]=='I':return I(enc(a[1]),enc(a[2]))
 assert a[0]=='Q';return Q(numeral(a[1]),enc(a[2]))

def apps(p,*args):
 for a in args:p=mp(p,a)
 return p
stack=[];trace=[];branches=Counter()
def mark(s):branches[s]+=1

def recursive(kind,phase):
 def deco(fn):
  @lru_cache(None)
  @wraps(fn)
  def wrapped(a,*args):
   assert all(i>0 for i in labs(a)) and all(type(i)is int and i>0 for i in args)
   rank=(ht(a),phase)
   if stack:assert rank<stack[-1][0],('nondecreasing recursion',kind,a,args,stack[-1])
   stack.append((rank,kind,a,args));trace.append({'kind':kind,'formula':a,'args':args,'height':rank[0],'phase':phase})
   try:return fn(a,*args)
   finally:stack.pop()
  return wrapped
 return deco

@recursive('V',0)
def Vac(a,z):
 assert z not in fv(a)
 nz=numeral(z);ea=enc(a)
 if a[0]=='F':mark('V_false');out=call('falsityVacuity',nz)
 elif a[0]=='R':
  mark('V_atom');out=call('primitiveMembershipVacuity',numeral(a[1]),numeral(a[2]),nz)
 elif a[0]=='I':
  mark('V_implication');u,v=a[1:]
  out=apps(call('implicationVacuityQuantifiedAntecedent',nz,enc(u),enc(v)),gen(nz,Vac(u,z)),Vac(v,z))
 else:
  u,b=a[1:];nu=numeral(u)
  if u!=z:
   mark('V_other_binder');out=mp(call('quantifierVacuityQuantifiedInput',nu,nz,enc(b)),gen(nu,Vac(b,z)))
  else:
   mark('V_same_binder');w=1+max({z}|set(labs(b)));nw=numeral(w);c=subst(b,z,w)
   left,right=Alpha(b,z,w);rr=Q(nw,enc(c))
   paid=mp(call('quantifierVacuityQuantifiedInput',nw,nz,enc(c)),gen(nw,Vac(c,z)))
   out=apps(call('vacuityThroughRetract',nz,ea,rr),left,paid,gen(nz,right))
 assert nodes[out][2]==I(ea,Q(nz,ea)) and not nodes[out][3]
 return out

def qlift(z,x,y,a,b,pair):
 assert z!=x and z!=y
 nz,nx,ny=numeral(z),numeral(x),numeral(y)
 f=mp(call('primitiveEqualityForallLift',nx,ny,nz,enc(a),enc(b)),gen(nz,pair[0]))
 r=mp(call('primitiveEqualityForallLift',nx,ny,nz,enc(b),enc(a)),gen(nz,pair[1]))
 return f,r

@recursive('T',0)
def Transport(a,x,y):
 b=subst(a,x,y);ea,eb=enc(a),enc(b);nx,ny=numeral(x),numeral(y);h=E(ny,nx)
 if x==y or x not in fv(a):
  mark('T_identity');f=r=call('conditionalIdentity',h,ea)
 elif a[0]=='R':
  i,j=a[1:]
  if i==x and j==x:kind='Diagonal';args=(nx,ny)
  elif i==x:kind='First';args=(nx,ny,numeral(j))
  else:assert j==x;kind='Second';args=(nx,ny,numeral(i))
  mark('T_atom_'+kind);f=call('rAtom'+kind+'Forward',*args);r=call('rAtom'+kind+'Reverse',*args)
 elif a[0]=='I':
  mark('T_implication');u,v=a[1:];uu,vv=b[1:];uf,ur=Transport(u,x,y);vf,vr=Transport(v,x,y)
  args=(h,enc(u),enc(uu),enc(v),enc(vv))
  f=apps(call('conditionalImplicationForward',*args),ur,vf)
  r=apps(call('conditionalImplicationReverse',*args),uf,vr)
 else:
  z,c=a[1:]
  if z!=y:
   mark('T_safe_quantifier');f,r=qlift(z,x,y,c,subst(c,x,y),Transport(c,x,y))
  else:
   mark('T_capture');w=1+max({x,y}|set(labs(c)));d=subst(c,y,w);e=subst(d,x,y)
   af,ar=Alpha(c,y,w);tf,tr=qlift(w,x,y,d,e,Transport(d,x,y))
   middle=Q(numeral(w),enc(d))
   f=apps(call('conditionalPrecompose',h,ea,middle,eb),af,tf)
   r=apps(call('conditionalPostcompose',h,eb,middle,ea),ar,tr)
 assert nodes[f][2]==I(h,I(ea,eb)) and nodes[r][2]==I(h,I(eb,ea))
 assert not nodes[f][3] and not nodes[r][3]
 return f,r

@recursive('Alpha',1)
def Alpha(a,x,y):
 assert y not in fv(a)-{x}
 b=subst(a,x,y);ea,eb=enc(a),enc(b);nx,ny=numeral(x),numeral(y)
 if x==y:
  mark('Alpha_identity');f=r=identity(Q(nx,ea))
 else:
  mark('Alpha_main');tf,tr=Transport(a,x,y);vbx=Vac(b,x);vay=Vac(a,y)
  swapped=mp(call('exchange',E(ny,nx),ea,eb),tf)
  spec=apps(call('nativeSpecializationQuantifiedInputs',nx,ny,ea,eb),gen(nx,swapped),gen(nx,vbx))
  f=apps(call('nativeAlphaLiftQuantifiedInputs',nx,ny,ea,eb),gen(nx,vay),gen(ny,spec))
  backwards=compose(ax('SYM',nx,ny),tr)
  swapped_r=mp(call('exchange',E(nx,ny),eb,ea),backwards)
  spec_r=apps(call('nativeSpecializationQuantifiedInputs',ny,nx,eb,ea),gen(ny,swapped_r),gen(ny,vay))
  r=apps(call('nativeAlphaLiftQuantifiedInputs',ny,nx,eb,ea),gen(ny,vbx),gen(nx,spec_r))
 assert nodes[f][2]==I(Q(nx,ea),Q(ny,eb)) and nodes[r][2]==I(Q(ny,eb),Q(nx,ea))
 assert not nodes[f][3] and not nodes[r][3]
 return f,r

source=('Q',2,('R',1,2));target=('Q',3,('R',2,3))
assert subst(source,1,2)==target
f,r=Alpha(source,1,2)
added=[export('positiveCaptureAlphaForward',(),f),export('positiveCaptureAlphaReverse',(),r)]
assert branches['T_capture'] and branches['V_same_binder']
cert={'format':'finite-native-positive-recursive-example-v1','terms':terms,'templates':base['templates']+added,
 'roots':[s['name']for s in added],'parent_certificate_sha256':PARENT,'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-positive-recursive-example.json').write_bytes(data)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'CONCRETE_RECURSIVE_EXAMPLE_PRODUCER_TYPED',
 'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),'parent_sha256':PARENT,
 'templates':len(cert['templates']),'term_nodes':len(terms),'proof_builder_nodes':len(nodes),
 'root_rows':{s['name']:len(s['proof'])for s in added},'source_ast':source,'target_ast':target,
 'branches':dict(branches),'recursive_calls':trace,'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
 'scope':'One positive capture/shadowing example; no general correctness, numeral bound or kernel claim. Concrete NUM disequalities require direct checking.'}
(HERE/'native-positive-recursive-example-generation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='recursive_calls'}))
