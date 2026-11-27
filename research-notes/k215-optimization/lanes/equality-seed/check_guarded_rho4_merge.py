"""Small closed-Hilbert adapter for rho4 fusion; no machine/calculus claim."""
import importlib.util,json,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent
s=importlib.util.spec_from_file_location('base',HERE.parent/'logical-basis/upstream_check_derivation.py')
b=importlib.util.module_from_spec(s);s.loader.exec_module(b)
I,Q,N,NN,P=b.I,b.Q,b.N,b.NN,b.P
original=b.ax_formula
C=lambda a,c,x:I(Q(a,Q(c,x)),Q(c,Q(a,x)))
def axioms(name,args):
 if name=='DNE': return I(NN(args[0]),args[0])
 if name=='Fused':
  a,c,x,tail=args
  return N(I(C(a,c,x),tail))
 if name=='OldComm':return C(*args)
 if name=='OldTail':return N(args[0])
 return original(name,args)
b.ax_formula=axioms

def compose(f,g):
 h=b.hyp(b.form(f)[1]);return b.ded(h,b.mp(g,b.mp(f,h)))
def padding(a,n):
 x=a;f=b.ident(a);g=b.ident(a)
 for _ in range(n):
  h=b.hyp(x);u=b.ded(h,b.double(h));v=b.ax('DNE',x)
  f=compose(f,u);g=compose(v,g);x=NN(x)
 return x,f,g

def project(a,c,x,tail):
 gate=b.ax('Fused',a,c,x,tail);comm=C(a,c,x)
 h=b.hyp(N(comm));hc=b.hyp(comm)
 ct=b.ded(hc,b.mp(b.efq(tail),b.mp(h,hc)))
 cp=b.mp(b.ax('DNE',comm),b.ded(h,b.mp(gate,ct)))
 ht=b.hyp(tail);ci=b.mp(b.ax('K',tail,comm),ht)
 old=b.ded(ht,b.mp(gate,ci))
 return cp,old

a,c,A,tail=map(P,['a','b','A','old_tail'])
out={}
for n in (1,2,3):
 x,ap,pa=padding(A,n);comm,old=project(a,c,x,tail)
 left=b.normal(a,b.normal(c,ap));right=b.normal(c,b.normal(a,pa))
 out['rho4_padding_'+str(n)]=compose(compose(left,comm),right)
 out['old_bundle_padding_'+str(n)]=old
# Reverse presentation map, at an arbitrary admitted raw matrix.
x=P('raw_matrix');hc=b.ax('OldComm',a,c,x);hn=b.ax('OldTail',tail)
h=b.hyp(I(C(a,c,x),tail));out['old_to_fused']=b.ded(h,b.mp(hn,b.mp(h,hc)))
assert b.validate()
assert all(not b.nodes[i]['open'] for i in out.values())
assert all(b.form(out['rho4_padding_'+str(i)])==C(a,c,A) for i in (1,2,3))
record={'scope':'Schematic Hilbert adapter. DNE is a derived interface from retained rho6 and dominated rho8; Fused is the proposed guarded bundle after substituting its actual tail. Numeric guards are proved separately by strict growth of three double-negation paddings.','nodes':[{**n,'open':sorted(n['open'])} for n in b.nodes],'outputs':out}
raw=(json.dumps(record,separators=(',',':'))+'\n').encode();(HERE/'guarded-rho4-merge-certificate.json').write_bytes(raw)
# Stored replay reconstructs primitive formulas and open contexts.
def tup(x):return tuple(map(tup,x)) if isinstance(x,list) else x
r=json.loads(raw);ns=r['nodes'];fs=[];opens=[]
def replay(nodes):
 fs=[];opens=[]
 for k,n in enumerate(nodes):
  f=tup(n['formula']);args=tup(n['args']);ps=n['parents'];rule=n['rule'];op=set(n['open'])
  assert all(0<=p<k for p in ps)
  if rule=='hyp':assert args==(k,) and op=={k}
  elif rule=='mp':
   u,v=ps;assert fs[u]==I(fs[v],f) and op==opens[u]|opens[v]
  elif rule=='gen':
   assert len(ps)==1 and not opens[ps[0]] and not op and f==Q(args[0],fs[ps[0]])
  else:
   assert not ps and not op
   if rule=='K':want=I(args[0],I(args[1],args[0]))
   elif rule=='S':
    x,y,z=args;want=I(I(x,I(y,z)),I(I(x,y),I(x,z)))
   elif rule=='DNE':want=I(I(I(args[0],b.F),b.F),args[0])
   elif rule=='rho2':
    i,x,y=args;want=I(Q(i,I(x,y)),I(Q(i,x),Q(i,y)))
   elif rule=='rho6':
    i,x=args;want=I(N(Q(i,N(Q(i,x)))),x)
   elif rule=='Fused':
    i,j,x,t=args;want=N(I(I(Q(i,Q(j,x)),Q(j,Q(i,x))),t))
   elif rule=='OldComm':
    i,j,x=args;want=I(Q(i,Q(j,x)),Q(j,Q(i,x)))
   elif rule=='OldTail':want=N(args[0])
   else:raise AssertionError(rule)
   assert f==want
  fs.append(f);opens.append(op)
 return fs,opens
fs,op=replay(ns)
assert all(not op[i] for i in out.values())
for n in (1,2,3):assert fs[out['rho4_padding_'+str(n)]]==C(a,c,A)
mut=json.loads(raw);mut['nodes'][out['rho4_padding_3']]['formula']=list(b.F)
try:replay(mut['nodes'])
except AssertionError:negative=True
else:negative=False
assert negative
result={'status':'PASS_STORED_SCHEMATIC_ADAPTER','nodes':len(ns),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'outputs':list(out),'changed_goal_rejected':negative,'closed_GEN_only':True,'scope':record['scope']}
(HERE/'guarded-rho4-merge-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
