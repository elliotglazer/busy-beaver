"""Explicit two-instance vacuity adapter for the PA196-oriented K bundle."""
from pathlib import Path
import importlib.util,json,hashlib
H=Path(__file__).resolve().parent
s=importlib.util.spec_from_file_location('builder',H.parent/'logical-basis/upstream_check_derivation.py')
u=importlib.util.module_from_spec(s);s.loader.exec_module(u)
old=u.ax_formula
u.ax_formula=lambda name,args: u.I(u.N(u.N(args[0])),args[0]) if name=='DNE' else old(name,args)
I,N=u.I,u.N

def left(p):
    f=u.form(p);assert f[0]=='I' and f[2]==u.F
    a,b=f[1][1:]
    na=u.hyp(N(a));ha=u.hyp(a)
    ab=u.ded(ha,u.mp(u.efq(b),u.mp(na,ha)))
    return u.mp(u.ax('DNE',a),u.ded(na,u.mp(p,ab)))
def right(p):
    a,b=u.form(p)[1][1:]
    hb=u.hyp(b)
    return u.ded(hb,u.mp(p,u.mp(u.ax('K',b,a),hb)))
d,v,s,d2,v2,s2=map(u.P,['Delta_ab','Vpa_ab','KS_ab','Delta_ba','Vpa_ba','KS_ba'])
g1=N(I(d,I(v,s)));g2=N(I(d2,I(v2,s2)));target=N(I(d,I(v2,s)))
h1=u.hyp(g1);h2=u.hyp(g2)
pd=left(h1);pns=right(right(h1));pv2=left(right(h2))
hc=u.hyp(I(d,I(v2,s)))
out=u.ded(h1,u.ded(h2,u.ded(hc,u.mp(pns,u.mp(u.mp(hc,pd),pv2)))))
goal=I(g1,I(g2,target));assert u.form(out)==goal and not u.nodes[out]['open']
need=set()
def visit(i):
 if i in need:return
 for p in u.nodes[i]['parents']:visit(p)
 need.add(i)
visit(out);order=sorted(need);ids={x:i for i,x in enumerate(order)}
ts=[];di={}
def term(t):
 if t in di:return di[t]
 r=list(t) if t[0] in ['zero','parameter'] else [t[0]]+[term(c) for c in t[1:]]
 i=len(ts);ts.append(r);di[t]=i;return i
ns=[]
for i in order:
 n=u.nodes[i];assert not n['open']
 ns.append([n['rule'],term(n['formula']),[ids[p] for p in n['parents']],[term(a) for a in n['args']]])
r={'terms':ts,'nodes':ns,'output':ids[out],'goal':term(goal)}

def check(r,expected):
 fs=[]
 for row in r['terms']:fs.append(tuple(row) if row[0] in ['zero','parameter'] else (row[0],*[fs[x] for x in row[1:]]))
 F=('R',('zero',),('zero',));ii=lambda x,y:('I',x,y);nn=lambda x:ii(x,F);qq=lambda i,p:('Q',i,p)
 done=[]
 for j,(rule,f,ps,args) in enumerate(r['nodes']):
  f=fs[f];a=[fs[i] for i in args]
  if rule=='K':x,y=a;assert not ps and f==ii(x,ii(y,x))
  elif rule=='S':x,y,z=a;assert not ps and f==ii(ii(x,ii(y,z)),ii(ii(x,y),ii(x,z)))
  elif rule=='DNE':x,=a;assert not ps and f==ii(nn(nn(x)),x)
  elif rule=='rho6':i,x=a;assert not ps and f==ii(nn(qq(i,nn(qq(i,x)))),x)
  else:
   assert rule=='mp' and len(ps)==2 and not a and all(0<=p<j for p in ps)
   assert done[ps[0]]==ii(done[ps[1]],f)
  done.append(f)
 assert done[r['output']]==expected==fs[r['goal']]
raw=(json.dumps(r,separators=(',',':'))+'\n').encode();check(json.loads(raw),goal)
try:check(json.loads(raw),I(g1,I(g2,N(target))))
except AssertionError:pass
else:raise AssertionError('negative control accepted')
(H/'pa196-bundle-adapter-certificate.json').write_bytes(raw)
result={'status':'pass','nodes':len(ns),'terms':len(ts),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'resources':sorted(set(n[0] for n in ns)), 'statement':'BundlePA(a,b,c) -> (BundlePA(b,a,c) -> MappedKSafeBundle(a,b,c))','scope':'All modal and K matrices are arbitrary parameters. This finite Hilbert certificate uses no gate axiom and no G. Instantiate the two premises with guarded PA-K bundle axioms, whose guard sets coincide.','negative_control':'altered target rejected'}
(H/'pa196-bundle-adapter-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
