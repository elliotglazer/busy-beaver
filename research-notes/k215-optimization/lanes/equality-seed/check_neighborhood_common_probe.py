"""Schematic Hilbert proofs for the common-probe neighborhood equivalence.
Uses retained normal modal logic; no G, seed, equality or freshness axiom.
"""
from pathlib import Path
import importlib.util,json,hashlib
H=Path(__file__).resolve().parent
s=importlib.util.spec_from_file_location('builder',H.parent/'logical-basis/upstream_check_derivation.py')
u=importlib.util.module_from_spec(s);s.loader.exec_module(u)
old=u.ax_formula
u.ax_formula=lambda n,a: u.I(u.N(u.N(a[0])),a[0]) if n=='DNE' else old(n,a)
I,Q,R,N=u.I,u.Q,u.R,u.N
And=lambda a,b:N(I(a,N(b)))
Iff=lambda a,b:And(I(a,b),I(b,a))
def intro(p,q):
 a,b=u.form(p),u.form(q);h=u.hyp(I(a,N(b)))
 return u.ded(h,u.mp(u.mp(h,p),q))
def left(a,b):
 h=u.hyp(And(a,b));na=u.hyp(N(a));ha=u.hyp(a)
 ab=u.ded(ha,u.mp(u.efq(N(b)),u.mp(na,ha)))
 return u.ded(h,u.mp(u.ax('DNE',a),u.ded(na,u.mp(h,ab))))
def right(a,b):
 h=u.hyp(And(a,b));nb=u.hyp(N(b));ab=u.mp(u.ax('K',N(b),a),nb)
 return u.ded(h,u.mp(u.ax('DNE',b),u.ded(nb,u.mp(h,ab))))
def compose(p,q):
 _,a,b=u.form(p);assert u.form(q)[1]==b
 h=u.hyp(a);return u.ded(h,u.mp(q,u.mp(p,h)))
def refl(p):return intro(u.ident(p),u.ident(p))
def sym(p,q):
 h=u.hyp(Iff(p,q));f=u.mp(left(I(p,q),I(q,p)),h);r=u.mp(right(I(p,q),I(q,p)),h)
 return u.ded(h,intro(r,f))
def trans(p,q,r):
 h=u.hyp(Iff(p,q));k=u.hyp(Iff(q,r))
 pq=u.mp(left(I(p,q),I(q,p)),h);qp=u.mp(right(I(p,q),I(q,p)),h)
 qr=u.mp(left(I(q,r),I(r,q)),k);rq=u.mp(right(I(q,r),I(r,q)),k)
 return u.ded(h,u.ded(k,intro(compose(pq,qr),compose(rq,qp))))
def parts(v,a,b):return Q(v,Iff(R(v,a),R(v,b))),Q(v,Iff(R(a,v),R(b,v)))
def ev(v,a,b):return And(*parts(v,a,b))
def ev_refl(v,a):return intro(u.gen(v,refl(R(v,a))),u.gen(v,refl(R(a,v))))
def ev_sym(v,a,b):
 p,q=parts(v,a,b);h=u.hyp(And(p,q))
 pin=u.mp(left(p,q),h);pout=u.mp(right(p,q),h)
 v1=u.mp(u.normal(v,sym(R(v,a),R(v,b))),pin)
 v2=u.mp(u.normal(v,sym(R(a,v),R(b,v))),pout)
 return u.ded(h,intro(v1,v2))
def qtrans(v,p,q,r,x,y):
 th=u.normal(v,trans(p,q,r));inner=u.mp(th,x)
 return u.mp(u.mp(u.ax('rho2',v,Iff(q,r),Iff(p,r)),inner),y)
def ev_trans(v,a,b,c):
 p,q=parts(v,a,b);r,t=parts(v,b,c);h=u.hyp(And(p,q));k=u.hyp(And(r,t))
 pi=u.mp(left(p,q),h);po=u.mp(right(p,q),h);qi=u.mp(left(r,t),k);qo=u.mp(right(r,t),k)
 inside=qtrans(v,R(v,a),R(v,b),R(v,c),pi,qi)
 outside=qtrans(v,R(a,v),R(b,v),R(c,v),po,qo)
 return u.ded(h,u.ded(k,intro(inside,outside)))
v,a,b,c=map(u.P,['v','a','b','c'])
outs={'Ev_reflexivity':ev_refl(v,a),'Ev_symmetry':ev_sym(v,a,b),'Ev_transitivity':ev_trans(v,a,b,c)}
goals={'Ev_reflexivity':ev(v,a,a),'Ev_symmetry':I(ev(v,a,b),ev(v,b,a)),'Ev_transitivity':I(ev(v,a,b),I(ev(v,b,c),ev(v,a,c)))}
assert all(u.form(outs[n])==f and not u.nodes[outs[n]]['open'] for n,f in goals.items())
need=set()
def visit(i):
 if i in need:return
 for p in u.nodes[i]['parents']:visit(p)
 need.add(i)
for i in outs.values():visit(i)
order=sorted(need);ids={x:i for i,x in enumerate(order)};terms=[];ti={}
def term(t):
 if t in ti:return ti[t]
 row=list(t) if t[0] in ['zero','parameter'] else [t[0]]+[term(c) for c in t[1:]]
 i=len(terms);terms.append(row);ti[t]=i;return i
ns=[]
for i in order:
 n=u.nodes[i];assert not n['open']
 ns.append([n['rule'],term(n['formula']),[ids[p] for p in n['parents']],[term(a) for a in n['args']]])
r={'terms':terms,'nodes':ns,'outputs':{n:ids[i] for n,i in outs.items()},'goals':{n:term(f) for n,f in goals.items()}}

def check(r,expected):
 ts=[]
 for row in r['terms']:ts.append(tuple(row) if row[0] in ['zero','parameter'] else (row[0],*[ts[i] for i in row[1:]]))
 ii=lambda a,b:('I',a,b);qq=lambda i,p:('Q',i,p);F=('R',('zero',),('zero',));nn=lambda p:ii(p,F)
 done=[]
 for k,(rule,f,ps,argids) in enumerate(r['nodes']):
  f=ts[f];ar=[ts[i] for i in argids];assert all(0<=i<k for i in ps)
  if rule=='K':x,y=ar;assert not ps and f==ii(x,ii(y,x))
  elif rule=='S':x,y,z=ar;assert not ps and f==ii(ii(x,ii(y,z)),ii(ii(x,y),ii(x,z)))
  elif rule=='DNE':x,=ar;assert not ps and f==ii(nn(nn(x)),x)
  elif rule=='rho6':i,x=ar;assert not ps and f==ii(nn(qq(i,nn(qq(i,x)))),x)
  elif rule=='rho2':i,x,y=ar;assert not ps and f==ii(qq(i,ii(x,y)),ii(qq(i,x),qq(i,y)))
  elif rule=='gen':i,=ar;p,=ps;assert f==qq(i,done[p])
  else:
   assert rule=='mp' and not ar and len(ps)==2 and done[ps[0]]==ii(done[ps[1]],f)
  done.append(f)
 for n,i in r['outputs'].items():assert done[i]==expected[n]==ts[r['goals'][n]]
raw=(json.dumps(r,separators=(',',':'))+'\n').encode();check(json.loads(raw),goals)
wrong=dict(goals);wrong['Ev_symmetry']=I(ev(v,a,b),N(ev(v,b,a)))
try:check(json.loads(raw),wrong)
except AssertionError:pass
else:raise AssertionError('negative control accepted')
(H/'neighborhood-common-probe-certificate.json').write_bytes(raw)
result={'status':'pass','nodes':len(ns),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'outputs':list(outs),'resources':sorted({n[0] for n in ns}),
 'scope':'Exact common-probe Ev reflexivity/symmetry/transitivity. No binder alpha conversion or primitive-E transport is claimed. All GEN premises are closed because the stored certificate contains no hypotheses or deduction rule.'}
(H/'neighborhood-common-probe-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
