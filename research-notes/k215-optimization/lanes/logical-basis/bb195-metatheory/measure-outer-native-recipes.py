"""Typecheck and measure finite CLOSED-proof-hole outer recipes, without expansion.
Not an all-input syntax driver, source-row emitter, or kernel proof.
"""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,importlib.util
H=Path(__file__).resolve().parent;ROOT=H.parents[2]
p=H/'measure-native-template-size.py';spec=importlib.util.spec_from_file_location('size',p);sz=importlib.util.module_from_spec(spec);spec.loader.exec_module(sz)
INPUTS=[('alpha','native-alpha-assembly-certificate.json','4b782d298be1a0f7c31545a155bb08e2341a0582b693fe04b959c20ed4d20c30'),('glue','native-recursive-glue-certificate.json','509e09105eb4d4c7a7b5e36ce1482efcdd1643f34056199ab52868addf199891')]
LIB={};metas=[]
for label,name,pin in INPUTS:
 raw=(ROOT/'lanes/k-schema/viable-alternative'/name).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 cert=json.loads(raw);metrics=sz.measure(cert);terms=cert['terms']
 for t,m in zip(cert['templates'],metrics['templates']):
  # Common names share the exact accepted prefix; later branch numbers differ.
  if t['name'] not in LIB:LIB[t['name']]=(terms,t,m,label)
 metas.append({'branch':label,'file':name,'sha256':pin,'templates':len(cert['templates']),'C':metrics['safe_subset_C'],'d':metrics['safe_subset_d']})

def I(a,b):return ('I',a,b)
def Q(x,a):return ('Q',x,a)
def E(x,y):return ('E',x,y)
def R(x,y):return ('R',x,y)
def const(n):return ('NUM',n)
def var(n):return ('VAR',n)
@lru_cache(None)
def profile(t):
 if t[0]=='VAR':return {t[1]:0}
 if t[0]=='NUM':return {'#literal':0}
 return {k:d+1 for k,d in sz.merge(profile(t[1]),profile(t[2])).items()}
def add(*ps):
 out={}
 for p in ps:
  for k,v in p.items():out[k]=out.get(k,0)+v
 return out

def instantiate(terms,t,mapping):
 @lru_cache(None)
 def go(i):
  if i in mapping:return mapping[i]
  a=terms[i]
  if a[0]=='NUM':return const(a[1])
  assert a[0] in {'I','Q','R','E'},('foreign variable',a)
  return (a[0],go(a[1]),go(a[2]))
 return go(t)

class Recipe:
 def __init__(self,name,guards=()):
  self.name=name;self.rows=[];self.guards={frozenset(g) for g in guards};self.allprofile={};self.holes={}
 def row(self,rule,out,cost,args,extra=None):
  i=len(self.rows);self.rows.append({'rule':rule,'output':out,'cost':cost,'args':args})
  self.allprofile=sz.merge(self.allprofile,profile(out),extra or {})
  return i
 def hole(self,name,out):
  assert name not in self.holes;self.holes[name]=out
  return self.row('CLOSED_HOLE',out,{name:1},[name])
 def call(self,name,*args):
  terms,t,m,branch=LIB[name];assert len(args)==len(t['parameters'])
  mapping=dict(zip(t['parameters'],args))
  assert not t['guards'],'The outer recipes use unguarded public roots only'
  for a,b in t.get('disequalities',[]):
   pair=frozenset((instantiate(terms,a,mapping),instantiate(terms,b,mapping)))
   assert len(pair)==2 and pair in self.guards,(self.name,name,pair)
  p={}
  for param,actual in zip(m['parameter_depths'],args):
   if param['depth'] is not None:p=sz.merge(p,{k:d+param['depth'] for k,d in profile(actual).items()})
  if m['literal_constructor_depth'] is not None:p=sz.merge(p,{'#literal':m['literal_constructor_depth']})
  p=sz.merge(p,*(profile(a) for a in args))
  out=instantiate(terms,t['output'],mapping)
  return self.row('CALL',out,{'#':m['endpoint_tree_nodes']},[branch,name,args],p)
 def mp(self,major,minor):
  p=self.rows[major];q=self.rows[minor]
  assert p['output'][0]=='I' and p['output'][1]==q['output'],(self.name,major,minor,p['output'],q['output'])
  return self.row('MP',p['output'][2],add({'#':1},p['cost'],q['cost']),[major,minor])
 def gen(self,label,prior):
  # Every hole is explicitly CLOSED. All calls are closed accepted theorems.
  p=self.rows[prior]
  return self.row('GEN',Q(label,p['output']),add({'#':1},p['cost']),[label,prior])
 def sym(self,x,y):return self.row('SYM',I(E(x,y),E(y,x)),{'#':1},[x,y])
 def apply(self,name,args,*premises):
  p=self.call(name,*args)
  for q in premises:p=self.mp(p,q)
  return p
 def finish(self,roots,wants):
  assert [self.rows[i]['output'] for i in roots]==wants,(self.name,'wrong endpoint')
  costs=add(*(self.rows[i]['cost'] for i in roots))
  return {'name':self.name,'guard_pairs':[list(x) for x in self.guards],'closed_holes':self.holes,'roots':roots,'root_outputs':wants,'tree_cost':costs,'new_numeric_depth_profile':self.allprofile,'new_numeric_depth':max(self.allprofile.values()),'rows':self.rows}

x,y,z,w,A,Ap,B,Bp,C,D=[var(n) for n in ['x','y','z','w','A','Ap','B','Bp','C','D']]
HH=E(y,x);outputs=[]
def done(r,roots,wants):outputs.append(r.finish(roots,wants))
# Constant/atomic V recipes. Positive grammar has Bot, no Top.
r=Recipe('V_Bot');p=r.call('falsityVacuity',z);done(r,[p],[I(const(1),Q(z,const(1)))])
r=Recipe('V_Mem',[(z,x),(z,y)]);p=r.call('primitiveMembershipVacuity',x,y,z);done(r,[p],[I(R(x,y),Q(z,R(x,y)))])
r=Recipe('V_Imp');a=r.hole('V_A',I(A,Q(z,A)));b=r.hole('V_B',I(B,Q(z,B)));p=r.apply('implicationVacuityQuantifiedAntecedent',[z,A,B],r.gen(z,a),b);done(r,[p],[I(I(A,B),Q(z,I(A,B)))])
r=Recipe('V_Q_different');v=r.hole('V_A',I(A,Q(z,A)));p=r.apply('quantifierVacuityQuantifiedInput',[x,z,A],r.gen(x,v));done(r,[p],[I(Q(x,A),Q(z,Q(x,A)))])
r=Recipe('V_Q_same');L=Q(z,A);RR=Q(w,C)
af=r.hole('Alpha_forward',I(L,RR));ar=r.hole('Alpha_reverse',I(RR,L));v=r.hole('V_C',I(C,Q(z,C)))
vq=r.apply('quantifierVacuityQuantifiedInput',[w,z,C],r.gen(w,v))
p=r.apply('vacuityThroughRetract',[z,L,RR],af,vq,r.gen(z,ar));done(r,[p],[I(L,Q(z,L))])
# T returns a pair. Identical roots are charged twice in a tree-pair bound.
r=Recipe('T_identity');p=r.call('conditionalIdentity',HH,A);done(r,[p,p],[I(HH,I(A,A))]*2)
for kind,old,new,args in [('First',R(x,A),R(y,A),[x,y,A]),('Second',R(A,x),R(A,y),[x,y,A]),('Diagonal',R(x,x),R(y,y),[x,y])]:
 r=Recipe('T_atom_'+kind);f=r.call('rAtom'+kind+'Forward',*args);b=r.call('rAtom'+kind+'Reverse',*args);done(r,[f,b],[I(HH,I(old,new)),I(HH,I(new,old))])
r=Recipe('T_Imp');af=r.hole('T_A_forward',I(HH,I(A,Ap)));ar=r.hole('T_A_reverse',I(HH,I(Ap,A)));bf=r.hole('T_B_forward',I(HH,I(B,Bp)));br=r.hole('T_B_reverse',I(HH,I(Bp,B)))
f=r.apply('conditionalImplicationForward',[HH,A,Ap,B,Bp],ar,bf);b=r.apply('conditionalImplicationReverse',[HH,A,Ap,B,Bp],af,br);done(r,[f,b],[I(HH,I(I(A,B),I(Ap,Bp))),I(HH,I(I(Ap,Bp),I(A,B)))])
r=Recipe('T_Q_safe',[(z,x),(z,y)]);f=r.hole('T_A_forward',I(HH,I(A,C)));b=r.hole('T_A_reverse',I(HH,I(C,A)));p=r.apply('primitiveEqualityForallLift',[x,y,z,A,C],r.gen(z,f));q=r.apply('primitiveEqualityForallLift',[x,y,z,C,A],r.gen(z,b));done(r,[p,q],[I(HH,I(Q(z,A),Q(z,C))),I(HH,I(Q(z,C),Q(z,A)))])
r=Recipe('T_Q_capture',[(w,x),(w,y)]);L=Q(y,A);RR=Q(w,C);S=Q(w,D)
af=r.hole('Alpha_forward',I(L,RR));ar=r.hole('Alpha_reverse',I(RR,L));tf=r.hole('T_C_forward',I(HH,I(C,D)));tr=r.hole('T_C_reverse',I(HH,I(D,C)))
f=r.apply('primitiveEqualityForallLift',[x,y,w,C,D],r.gen(w,tf));b=r.apply('primitiveEqualityForallLift',[x,y,w,D,C],r.gen(w,tr));f=r.apply('conditionalPrecompose',[HH,L,RR,S],af,f);b=r.apply('conditionalPostcompose',[HH,S,RR,L],ar,b);done(r,[f,b],[I(HH,I(L,S)),I(HH,I(S,L))])
# Alpha identity with no numeric alias conversion.
r=Recipe('Alpha_identity');L=Q(x,A);k1=r.call('k',L,I(L,L));k2=r.call('k',L,L);p=r.apply('nativeS',[L,I(L,L),L],k1,k2);done(r,[p,p],[I(L,L)]*2)
# Nontrivial Alpha from the SAME source/target pair, not inverse substitution.
r=Recipe('Alpha_general');tf=r.hole('T_forward',I(HH,I(A,C)));tr=r.hole('T_reverse',I(HH,I(C,A)));vc=r.hole('V_C_x',I(C,Q(x,C)));va=r.hole('V_A_y',I(A,Q(y,A)))
def direction(r,x,y,A,C,tf,vc,va):
 H0=E(y,x);ex=r.apply('exchange',[H0,A,C],tf)
 sp=r.apply('nativeSpecializationQuantifiedInputs',[x,y,A,C],r.gen(x,ex),r.gen(x,vc))
 return r.apply('nativeAlphaLiftQuantifiedInputs',[x,y,A,C],r.gen(x,va),r.gen(y,sp))
f=direction(r,x,y,A,C,tf,vc,va)
tr2=r.apply('composition',[E(x,y),E(y,x),I(C,A)],r.sym(x,y),tr)
b=direction(r,y,x,C,A,tr2,va,vc)
done(r,[f,b],[I(Q(x,A),Q(y,C)),I(Q(y,C),Q(x,A))])
C0=max(o['tree_cost'].get('#',0) for o in outputs if not o['name'].startswith('Alpha'))
CA=max(o['tree_cost'].get('#',0) for o in outputs if o['name'].startswith('Alpha'))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'FINITE_CLOSED_HOLE_RECIPE_TYPECHECK_AND_SIZE_PASS','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'input_libraries':metas,'C0_V_T':C0,'CA_Alpha':CA,'Csum':C0+CA,'all_new_numeral_depth':max(o['new_numeric_depth'] for o in outputs),'recipes':outputs,'scope':'Conditional finite closed-proof-hole recipes only. No recursive syntax driver, row emission, full standard-Q translation, or kernel theorem. Top is intentionally excluded.'}
p=H/'outer-native-recipes-measurement.json';assert not p.exists();raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<1024*1024;p.write_bytes(raw)
print(json.dumps({k:report[k] for k in ('status','C0_V_T','CA_Alpha','Csum','all_new_numeral_depth')},indent=2));print('output bytes',len(raw));print('output SHA256',hashlib.sha256(raw).hexdigest())
for o in outputs:print(o['name'],o['tree_cost'],o['new_numeric_depth'])