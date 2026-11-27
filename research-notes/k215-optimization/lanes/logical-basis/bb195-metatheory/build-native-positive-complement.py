"""R-only complement existence from the exact native CADJ(x,x) instance."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-as-domain-irreflexivity-certificate.json'
PIN='cde5a8d709a520ddc1ee6794328197f55c19a9a2155a2187766db241edafcbaf'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py'
assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
x=T('VAR','NativeComplement','x');z=E(x,x);u=R(x,x)
p=R(x,u);r=R(z,u);e=E(u,x);q=I(p,e)
M=AND(I(q,r),I(r,q));C=AND(I(N(p),r),I(r,N(p)))
rawcadj=dne(neg_imp_right(neg_imp_right(call('oldGateFromQ218',x,x,ZERO))))
assert nodes[rawcadj][2]==EX(z,Q(u,M))
hm=hyp(M)
q_r=neg_imp_left(hm);r_q=dne(neg_imp_right(hm))
# Reverse direction: R(z,u), R(x,u) force E(u,x), then R(x,x), contradiction.
hr=hyp(r);hp=hyp(p)
he=mp(mp(r_q,hr),hp)
rr=mp(mp(ax('H4',u,x,x),he),hp)
ff=mp(call('nativeIrreflexivityPositiveLabel',x),rr)
r_np=abstract(hr,abstract(hp,ff))
# Forward direction: not R(x,u) implies its implication to E(u,x).
hnp=hyp(N(p));hp=hyp(p)
qq=abstract(hp,explode(mp(hnp,hp),e))
np_r=abstract(hnp,mp(q_r,qq))
# Pair both directions in their exact native conjunction order.
hneg=hyp(I(I(N(p),r),N(I(r,N(p)))))
pair=abstract(hneg,mp(mp(hneg,np_r),r_np))
m_c=abstract(hm,pair)
assert nodes[m_c][2]==I(M,C)
lifted=lift(u,m_c)
exmap=contra(lift(z,contra(lifted)))
endpoint=mp(exmap,rawcadj)
assert nodes[endpoint][2]==EX(z,Q(u,C))
new=[export('nativeComplementMatrixTransport',(x,),m_c,diseq=[[x,ZERO]]),
 export('nativePositiveComplementExists',(x,),endpoint,diseq=[[x,ZERO]])]
c=dict(base);c.update(format='native-positive-complement-exists-v1',templates=base['templates']+new,
 roots=[s['name'] for s in new],parent_certificate_sha256=PIN)
out=H/'native-positive-complement-certificate.json';assert not out.exists()
raw=(json.dumps(c,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;out.write_bytes(raw)
reader=H/'check-native-irreflexivity-r00.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
proved,sizes,depths,counts=env['check'](c)
negative=[]
for mode in ('missing_nonzero','wrong_H4_order','wrong_inner_gen','wrong_existential_binder'):
 bad=copy.deepcopy(c);s=bad['templates'][-1]
 if mode=='missing_nonzero':s['disequalities']=[]
 elif mode=='wrong_H4_order':
  a=next(r for r in s['proof'] if r['rule']=='H4')['args'];a[0],a[1]=a[1],a[0]
 elif mode=='wrong_inner_gen':next(r for r in s['proof'] if r['rule']=='GEN')['args'][0]=x
 else:s['output']=EX(x,Q(u,C))
 try:env['check'](bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW',
 'parent_sha256':PIN,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),
 'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in new},
 'negative_controls':negative,'scope':'Exact computed-binder R-only complement witness for positive source label x; not an adjunction theorem.'}
out=H/'native-positive-complement-check.json';assert not out.exists();out.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
