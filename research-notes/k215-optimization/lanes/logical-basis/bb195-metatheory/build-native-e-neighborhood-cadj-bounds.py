"""Primitive E implies the exact R-neighborhood, with raw CADJ matrix transforms."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-r-only-library-q218.json';PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
def iff(a,b):return AND(I(a,b),I(b,a))
def nb(a,b,q):return AND(Q(q,iff(R(a,q),R(b,q))),Q(q,iff(R(q,a),R(q,b))))
def intro(p,q):
 h=hyp(I(nodes[p][2],N(nodes[q][2])))
 return abstract(h,mp(mp(h,p),q))
a,b,q=[T('VAR','NativeENeighborhood',v) for v in ('a','b','q')]
e=E(a,b);he=hyp(e)
left=abstract(he,intro(mp(call('rAtomFirstReverse',b,a,q),he),mp(call('rAtomFirstForward',b,a,q),he)))
right=abstract(he,intro(mp(call('rAtomSecondReverse',b,a,q),he),mp(call('rAtomSecondForward',b,a,q),he)))
vac=call('primitiveEqualityVacuity',b,a,q)
leftq=compose(vac,lift(q,left));rightq=compose(vac,lift(q,right))
he=hyp(e);out=abstract(he,intro(mp(leftq,he),mp(rightq,he)))
assert nodes[out][2]==I(e,nb(a,b,q))
new=[export('nativeEqualityImpliesNeighborhood',(a,b,q),out,diseq=[[q,a],[q,b]])]
# Transform the raw CADJ upper and unpointed lower bounds UNDER its Q_u.
a,b,z,u,v=[T('VAR','NativeCADJBounds',name) for name in ('a','b','z','u','v')]
p=R(a,u);r=R(z,u);e=E(u,b);qq=I(p,e)
M=AND(I(qq,r),I(r,qq));Hmatrix=Q(u,M);NN=nb(u,b,v)
hm=hyp(M);hr=hyp(r);hp=hyp(p)
rq=dne(neg_imp_right(hm));ee=mp(mp(rq,hr),hp)
nn=mp(call('nativeEqualityImpliesNeighborhood',u,b,v),ee)
up=abstract(hm,abstract(hr,abstract(hp,nn)))
upper=lift(u,up);assert nodes[upper][2]==I(Hmatrix,Q(u,I(r,I(p,NN))))
new.append(export('rawCadjNeighborhoodUpperBound',(a,b,z,u,v),upper,diseq=[[v,u],[v,b]]))
hm=hyp(M);hnp=hyp(N(p));hp=hyp(p)
qqproof=abstract(hp,explode(mp(hnp,hp),e))
rr=mp(neg_imp_left(hm),qqproof)
lo=abstract(hm,abstract(hnp,rr));lower=lift(u,lo)
assert nodes[lower][2]==I(Hmatrix,Q(u,I(N(p),r)))
new.append(export('rawCadjUnpointedLowerBound',(a,b,z,u),lower))
c=dict(base);c.update(format='native-e-neighborhood-cadj-bounds-v1',templates=base['templates']+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN)
pout=H/'native-e-neighborhood-cadj-bounds-certificate.json';assert not pout.exists()
raw=(json.dumps(c,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;pout.write_bytes(raw)
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];proved,sizes,depths,counts=replay(c)
negative=[]
for mode in ('remove_probe_a_guard','remove_upper_probe_u_guard','swap_upper_order','wrong_lower_polarity','reverse_e_direction'):
 bad=copy.deepcopy(c)
 if mode=='remove_probe_a_guard':bad['templates'][-3]['disequalities']=bad['templates'][-3]['disequalities'][1:]
 elif mode=='remove_upper_probe_u_guard':bad['templates'][-2]['disequalities']=bad['templates'][-2]['disequalities'][1:]
 elif mode=='swap_upper_order':bad['templates'][-2]['output']=I(Hmatrix,Q(u,I(p,I(r,NN))))
 elif mode=='wrong_lower_polarity':bad['templates'][-1]['output']=I(Hmatrix,Q(u,I(p,r)))
 else:
  s=bad['templates'][-3];a0,b0,q0=s['parameters'];s['output']=I(nb(a0,b0,q0),E(a0,b0))
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in new},
 'negative_controls':negative,'scope':'E-to-neighborhood and two R-only raw-CADJ consequences. No primitive E specialization, no alias, no combined CADJ or adjunction axiom.'}
pout=H/'native-e-neighborhood-cadj-bounds-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
