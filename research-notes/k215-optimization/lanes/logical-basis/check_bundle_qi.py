"""Build exact guarded-bundle -> quantified stability schematic certificate."""
import importlib.util,json,hashlib
from pathlib import Path
B=Path(__file__).parent
s=importlib.util.spec_from_file_location('u',B/'upstream_check_derivation.py');u=importlib.util.module_from_spec(s);s.loader.exec_module(u)
old=u.ax_formula

def literal_bundle(a,b,c):
 assert c==u.fresh(a,b)
 qi=u.I(u.Q(a,b),u.Q(a,u.Q(a,b)))
 v=u.I(u.R(a,b),u.Q(c,u.R(a,b)))
 return u.N(u.I(qi,u.I(v,u.nks(a,b,c))))

def ax(name,args):
 assert name not in ('QI','Q_stability','bundle')
 if name=='BundleQI':return literal_bundle(*args)
 return old(name,args)
u.ax_formula=ax

a,b=u.P('i'),u.P('A');c=u.fresh(a,b)
qi=u.I(u.Q(a,b),u.Q(a,u.Q(a,b)))
v=u.I(u.R(a,b),u.Q(c,u.R(a,b))); tail=u.I(v,u.nks(a,b,c))
hn=u.hyp(u.N(qi));hq=u.hyp(qi)
q_to_tail=u.ded(hq,u.mp(u.efq(tail),u.mp(hn,hq)))
nnqi=u.ded(hn,u.mp(u.ax('BundleQI',a,b,c),q_to_tail))
qs=u.persistence_stable(u.Q(a,b),a,nnqi)
goal=u.I(u.NN(u.Q(a,b)),u.Q(a,b))
assert u.form(qs)==goal and not u.nodes[qs]['open'] and u.validate()
needed=set()
def visit(k):
 if k in needed:return
 for p in u.nodes[k]['parents']:visit(p)
 needed.add(k)
visit(qs);order=sorted(needed);remap={k:j for j,k in enumerate(order)}
nodes=[]
for k in order:
 n=u.nodes[k];assert not n['open']
 nodes.append({**n,'parents':[remap[p] for p in n['parents']],'open':[]})
cert={'nodes':nodes,'outputs':{'quantified_stability':remap[qs]}}
data=json.dumps(cert,separators=(',',':')).encode()+b'\n';assert len(data)<2_000_000
(B/'bundle-qi-certificate.json').write_bytes(data)
record={'status':'BUILT_FOR_INDEPENDENT_CHECK','nodes':len(nodes),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'goal':goal,'axioms':sorted({n['rule'] for n in nodes}-{'mp','gen'}),'scope':'K/S+rho1/rho2/rho6+new guarded literal bundle. No standalone QI/QS axiom.'}
(B/'bundle-qi-result.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:record[k] for k in ('status','nodes','bytes','axioms')}))
