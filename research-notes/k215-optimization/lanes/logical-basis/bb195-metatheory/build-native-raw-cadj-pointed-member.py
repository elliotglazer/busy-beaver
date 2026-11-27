"""Pointed-member consequence of an arbitrary raw CADJ matrix, without E UI."""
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
a,b,z,u=[T('VAR','CADJPoint',v) for v in ('a','b','z','u')]
e=E(u,b);p=R(a,u);r=R(z,u);B=R(z,b);q=I(p,e)
M=AND(I(q,r),I(r,q));Hmatrix=Q(u,M)
hm=hyp(M);he=hyp(e)
rr=mp(neg_imp_left(hm),mp(call('k',e,p),he))
out=mp(mp(ax('H4',u,b,z),he),rr)
transform=abstract(hm,abstract(he,out))
assert nodes[transform][2]==I(M,I(e,B))
underq=lift(u,transform)
# Correct orientation Ex_u E(u,b) supplied by H5 and symmetry.
sym=ax('SYM',b,u)
exmap=contra(lift(u,contra(sym)))
ex_e=mp(exmap,ax('H5',u,b))
assert nodes[ex_e][2]==EX(u,e)
vac=call('primitiveMembershipVacuity',z,b,u)
elim=mp(call('existsElimQuantifiedVacuity',u,e,B),gen(u,vac))
hH=hyp(Hmatrix)
result=mp(mp(elim,mp(underq,hH)),ex_e)
result=abstract(hH,result)
assert nodes[result][2]==I(Hmatrix,B)
s=export('rawCadjPointedMember',(a,b,z,u),result,diseq=[[u,z],[u,b]])
c=dict(base);c.update(format='native-raw-cadj-pointed-member-v1',templates=base['templates']+[s],roots=[s['name']],parent_certificate_sha256=PIN)
pout=H/'native-raw-cadj-pointed-member-certificate.json';assert not pout.exists()
raw=(json.dumps(c,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;pout.write_bytes(raw)
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];proved,sizes,depths,counts=replay(c)
negative=[]
for mode in ('missing_u_b','missing_u_z','wrong_H5_order','wrong_H4_order','wrong_output'):
 bad=copy.deepcopy(c);ss=bad['templates'][-1]
 if mode=='missing_u_b':ss['disequalities']=ss['disequalities'][:1]
 elif mode=='missing_u_z':ss['disequalities']=ss['disequalities'][1:]
 elif mode=='wrong_H5_order':next(r for r in ss['proof'] if r['rule']=='H5')['args'].reverse()
 elif mode=='wrong_H4_order':
  args=next(r for r in ss['proof'] if r['rule']=='H4')['args'];args[0],args[1]=args[1],args[0]
 else:ss['output']=I(Hmatrix,R(b,z))
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'root':s['name'],'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],
 'negative_controls':negative,'scope':'Raw CADJ matrix implies pointed R member. No new alias, no raw-E specialization, no full adjunction axiom.'}
pout=H/'native-raw-cadj-pointed-member-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
