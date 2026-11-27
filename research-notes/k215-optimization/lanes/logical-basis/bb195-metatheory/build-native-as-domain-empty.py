"""Finite native proof of the full AS empty axiom on the parameter domain."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-as-empty-witness-matrix-certificate.json'
PIN='730f42fb7fa8647c5f449329f744f6511503cc70a3dc24349b977012ee7ef041'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py'
assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
a,z,x,u=[T('VAR','ASFullEmpty',v) for v in ('a','z','x','u')]
e=E(a,z);ez=E(z,a)
Dx=Q(u,I(R(a,u),R(x,u)));Dz=Q(u,I(R(a,u),R(z,u)))
empty_z=Q(x,I(Dx,N(R(z,x))))
# e -> D_a(z), with no specialization of the E predicate.
h3_domain=node('H3',(a,u,z),I(R(a,u),I(e,R(z,u))))
e_body=mp(call('exchange',R(a,u),e,R(z,u)),h3_domain)
e_domain=compose(call('primitiveEqualityVacuity',z,a,u),lift(u,e_body))
assert nodes[e_domain][2]==I(e,Dz)
# e -> D_a(x) -> R(z,x) -> F, using the concrete self-test instance.
h3_row=node('H3',(z,x,a),I(R(z,x),I(ez,R(a,x))))
he=hyp(e);hd=hyp(Dx);hr=hyp(R(z,x))
era=mp(mp(h3_row,hr),mp(ax('SYM',a,z),he))
rr=mp(mp(call('asDomainSelfTestInstance',a,x,u),hd),era)
false=mp(call('nativeIrreflexivityPositiveLabel',x),rr)
pointwise=abstract(he,abstract(hd,abstract(hr,false)))
assert nodes[pointwise][2]==I(e,I(Dx,N(R(z,x))))
e_empty=compose(call('primitiveEqualityVacuity',z,a,x),lift(x,pointwise))
assert nodes[e_empty][2]==I(e,empty_z)
# Closed conjunction introduction, expanded entirely through native implication.
he=hyp(e);hn=hyp(I(Dz,N(empty_z)))
false=mp(mp(hn,mp(e_domain,he)),mp(e_empty,he))
joined=abstract(he,abstract(hn,false))
P=AND(Dz,empty_z);assert nodes[joined][2]==I(e,P)
# Ex_z e -> Ex_z P, with actual duals and closed GEN_z.
exmap=contra(lift(z,contra(joined)))
endpoint=mp(exmap,ax('H5',z,a))
assert nodes[endpoint][2]==EX(z,P)
params=(a,z,x,u);guards=[[params[i],params[j]] for i in range(4) for j in range(i+1,4)]+[[x,ZERO]]
new=[export('asEmptyEqualityWitnessDomain',(a,z,u),e_domain,diseq=[[a,z],[a,u],[z,u]]),
     export('asEmptyEqualityWitnessMatrix',params,e_empty,diseq=guards),
     export('asDomainEmptyAxiom',params,endpoint,diseq=guards)]
c=dict(base);c.update(format='native-as-domain-empty-axiom-v1',templates=base['templates']+new,
 roots=[s['name'] for s in new],parent_certificate_sha256=PIN)
out=H/'native-as-domain-empty-certificate.json';assert not out.exists()
raw=(json.dumps(c,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;out.write_bytes(raw)
reader=H/'check-native-irreflexivity-r00.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
proved,sizes,depths,counts=env['check'](c)
negatives=[]
for mode in ('missing_x_freshness','missing_x_nonzero','wrong_H5_order','wrong_final_Gen','wrong_domain'):
 bad=copy.deepcopy(c);s=bad['templates'][-1]
 if mode=='missing_x_freshness':s['disequalities']=[p for p in s['disequalities'] if p!=[z,x]]
 elif mode=='missing_x_nonzero':s['disequalities']=s['disequalities'][:-1]
 elif mode=='wrong_H5_order':next(r for r in s['proof'] if r['rule']=='H5')['args'].reverse()
 elif mode=='wrong_final_Gen':
  [r for r in s['proof'] if r['rule']=='GEN'][-1]['args'][0]=a
 else:s['output']=EX(z,empty_z)
 try:env['check'](bad)
 except (AssertionError,KeyError,IndexError):negatives.append(mode)
 else:raise AssertionError(mode)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW',
 'parent_sha256':PIN,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),
 'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in new},
 'negative_controls':negatives,'scope':'Full interpreted AS empty axiom with exact R00 erasure dependency; no adjunction or arithmetic-domain theorem.'}
out=H/'native-as-domain-empty-check.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
