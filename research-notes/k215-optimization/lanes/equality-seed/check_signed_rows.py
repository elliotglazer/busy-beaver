"""Finite Hilbert proof over the signed-I equations; not the numeric codec."""
import json,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent
F=('F',);T=('T',)
def P(x):return('parameter',x)
def N(x):
 if x==F:return T
 if x==T:return F
 if x[0]=='N':return x[1]
 return('N',x)
def I(x,y):return N(x) if y==F else('I',x,y)
def Q(i,x):return('Q',i,x)
def Ex(i,x):return N(Q(i,N(x)))
def B(i,x):return I(x,Q(i,Ex(i,x)))
def rho6(i,x):return I(Ex(i,Q(i,x)),x)
def axform(name,args):
 if name=='K':x,y=args;return I(x,I(y,x))
 if name=='S':x,y,z=args;return I(I(x,I(y,z)),I(I(x,y),I(x,z)))
 if name=='rho6':return rho6(*args)
 if name=='B':return B(*args)
 raise ValueError(name)
nodes=[]
def emit(rule,f,parents=(),args=(),opened=()):
 nodes.append({'rule':rule,'formula':f,'parents':parents,'args':args,'open':sorted(opened)});return len(nodes)-1
def form(p):return nodes[p]['formula']
def ax(name,*args):return emit(name,axform(name,args),args=args)
def hyp(a):
 k=len(nodes);return emit('hyp',a,args=(k,),opened=(k,))
def mp(p,q,c):
 assert form(p)==I(form(q),c),(form(p),I(form(q),c))
 return emit('mp',c,(p,q),opened=set(nodes[p]['open'])|set(nodes[q]['open']))
def ident(a):
 x=mp(ax('S',a,I(a,a),a),ax('K',a,I(a,a)),I(I(a,I(a,a)),I(a,a)))
 return mp(x,ax('K',a,a),I(a,a))
def ded(h,p):
 a,f=form(h),form(p);n=nodes[p]
 if p==h:return ident(a)
 if h not in n['open']:return mp(ax('K',f,a),p,I(a,f))
 assert n['rule']=='mp'
 u,v=n['parents'];b=form(v)
 x=mp(ax('S',a,b,f),ded(h,u),I(I(a,b),I(a,f)))
 return mp(x,ded(h,v),I(a,f))
def efq(a):return ax('K',F,N(a))
def contra(p):
 a,b=form(p)[1:];hn=hyp(N(b));ha=hyp(a)
 f=mp(hn,mp(p,ha,b),F)
 return ded(hn,ded(ha,f))
def lukasiewicz(a,b,c,u):
 h=hyp(I(I(c,u),a));k=hyp(I(a,c));hb=hyp(b);nc=hyp(N(c));hc=hyp(c)
 cu=ded(hc,mp(efq(u),mp(nc,hc,F),u))
 f=mp(nc,mp(k,mp(h,cu,a),c),F)
 # Discharging nc yields NN(c), definitionally c.
 cc=ded(nc,f);assert form(cc)==c
 return ded(h,ded(k,ded(hb,cc)))
a,b,c,u,i=map(P,['A','B','C','U','i']);out={}
out['identity']=ident(a)
out['truth0']=ident(F)
out['truth6']=ident(T)
out['DNE']=ident(a)
out['QS']=ident(Q(i,a))
out['explosion']=efq(a)
out['rho8']=lukasiewicz(a,b,c,u)
assert form(out['DNE'])==I(N(N(a)),a)
assert form(out['QS'])==I(N(N(Q(i,a))),Q(i,a))
assert form(out['explosion'])==I(F,a)
six=I(T,T)
out['padding_forward']=ax('K',a,six)
h=hyp(I(six,a));out['padding_reverse']=ded(h,mp(h,out['truth6'],a))
# Equivalent modal symmetry presentations. These outputs retain a modal axiom.
out['rho6_to_B']=contra(ax('rho6',i,N(a)))
assert form(out['rho6_to_B'])==B(i,a)
out['B_to_rho6']=contra(ax('B',i,N(a)))
assert form(out['B_to_rho6'])==rho6(i,a)

def tupled(x):return tuple(map(tupled,x)) if isinstance(x,list)else x
def replay(ns):
 fs=[];opens=[];leaves=[]
 for k,n in enumerate(ns):
  f=tupled(n['formula']);ps=n['parents'];args=tupled(n['args']);r=n['rule'];o=set(n['open'])
  assert all(0<=p<k for p in ps)
  if r=='hyp':assert args==(k,) and o=={k};ll=set()
  elif r=='mp':
   p,q=ps;assert fs[p]==I(fs[q],f);assert o==opens[p]|opens[q];ll=leaves[p]|leaves[q]
  else:
   assert not ps and not o
   if r=='K':x,y=args;want=I(x,I(y,x))
   elif r=='S':x,y,z=args;want=I(I(x,I(y,z)),I(I(x,y),I(x,z)))
   elif r=='rho6':i,x=args;want=I(N(Q(i,N(Q(i,x)))),x)
   elif r=='B':i,x=args;want=I(x,Q(i,N(Q(i,N(x)))))
   else:raise AssertionError(r)
   assert f==want;ll={r}
  fs.append(f);opens.append(o);leaves.append(ll)
 return fs,opens,leaves
rec={'format':'signed-I-normalized-Hilbert-v1','equations':['I(A,F)=N(A)','N(N(A))=A','N(F)=T','N(T)=F'],'nodes':nodes,'outputs':out}
raw=(json.dumps(rec,separators=(',',':'))+'\n').encode();(HERE/'signed-rows-certificate.json').write_bytes(raw)
r=json.loads(raw);fs,opened,leaves=replay(r['nodes'])
assert all(not opened[p] for p in out.values())
for k in out:
 if k not in ('rho6_to_B','B_to_rho6'):assert leaves[out[k]]<={'K','S'}
mut=json.loads(raw);mut['nodes'][out['rho8']]['formula']=list(F)
try:replay(mut['nodes'])
except AssertionError:rejected=True
else:rejected=False
assert rejected
# Modal frame 0->1,1->1: ordinary negation does not force symmetry.
R=((1,),(1,))
box=lambda p:tuple(all(p[j] for j in R[w]) for w in range(2))
neg=lambda p:tuple(not x for x in p)
diamond=lambda p:neg(box(neg(p)))
imp=lambda p,q:tuple(not x or y for x,y in zip(p,q))
p=(False,True)
assert imp(diamond(box(p)),p)==(False,True)
result={'status':'PASS_STORED_SIGNED_HILBERT_DERIVATIONS','nodes':len(nodes),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'axioms_by_output':{k:sorted(leaves[v])for k,v in out.items()},'changed_rho8_goal_rejected':rejected,'modal_rho6_counterexample':{'relation':R,'A':p,'rho6':imp(diamond(box(p)),p)},'scope':'Finite proofs over stated signed-I equations. Numeric codec/source and full K-model calibration are not supplied. Modal countermodel does not satisfy the full K seed.'}
(HERE/'signed-rows-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
