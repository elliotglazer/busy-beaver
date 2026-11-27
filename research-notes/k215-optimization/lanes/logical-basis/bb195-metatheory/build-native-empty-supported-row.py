"""Consume the AS empty axiom to construct a fully expanded empty supported row."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-as-domain-empty-certificate.json';PIN='32de16c03f1fd67c9542166c1edefae5bea3f47b51a65f6dbfd33751b2505612'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0;templates=list(base['templates'])
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
wellpath=H/'native-empty-row-supported-well-certificate.json';WPIN='e19d053cbe3fbdd49ef85000a8e6992bc0b5d5968e075240a24ad5c6b8badee8'
assert hashlib.sha256(wellpath.read_bytes()).hexdigest()==WPIN
other=json.loads(wellpath.read_text());mapping={}
for i,t in enumerate(other['terms']):mapping[i]=T(t[0],mapping[t[1]],mapping[t[2]]) if t[0] in ('I','Q','R','E') else T(*t)
for old in other['templates']:
 s=copy.deepcopy(old);s['parameters']=[mapping[i] for i in old['parameters']];s['output']=mapping[old['output']]
 for key in ('guards','disequalities'):s[key]=[[mapping[a],mapping[b]] for a,b in old.get(key,[])]
 if s['name'] in schemas:
  assert all(s[k]==schemas[s['name']].get(k,[]) for k in ('parameters','output','guards','disequalities'));continue
 for row in s['proof']:
  row['formula']=mapping[row['formula']];args=row['args'];kind=row['rule']
  if kind=='CALL':row['args']=[args[0],[mapping[x] for x in args[1]],args[2]]
  elif kind=='MP':pass
  elif kind=='GEN':row['args']=[mapping[args[0]],args[1]]
  elif kind=='R8':row['args']=[*[mapping[x] for x in args[:4]],args[4]]
  else:assert kind in ('H1','H2','H3','H4','H5','H6','SYM');row['args']=[mapping[x] for x in args]
 templates.append(s);schemas[s['name']]=s
prior=H/'build-native-empty-row-supported-well.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
mod=ast.parse(prior.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef) and n.name in ('vac','required')],type_ignores=[]),str(prior),'exec'))
num=lambda n:T('NUM',n)
d,w,r,c,p,u,v=[num(n) for n in (1,2,3,4,5,6,7)]
def D(x):return Q(w,I(R(d,w),R(x,w)))
def allD(x,A):return Q(x,I(D(x),A))
def right(x):return dne(neg_imp_right(x))
def intro(x,y):
 hh=hyp(I(nodes[x][2],N(nodes[y][2])))
 return abstract(hh,mp(mp(hh,x),y))
Pair=mapping[other['definitions']['Pair_uvp']];Empty=mapping[other['definitions']['Empty_r']];Well=mapping[other['definitions']['Well_rc']]
K=AND(D(p),AND(R(r,p),Pair));App=EX(p,K)
line=I(D(p),N(R(r,p)));hl=hyp(line);hk=hyp(K)
dp=neg_imp_left(hk);rrp=neg_imp_left(right(hk))
false=mp(mp(hl,dp),rrp)
local=abstract(hl,abstract(hk,false))
assert nodes[local][2]==I(line,N(K))
allimp=lift(p,local)
# Convert Qp not-K to not Ex_p K by direct double-negation introduction.
QnotK=Q(p,N(K));hq=hyp(QnotK);hnq=hyp(N(QnotK))
dni=abstract(hq,abstract(hnq,mp(hnq,hq)))
point=compose(allimp,dni);assert nodes[point][2]==I(Empty,N(App))
he=hyp(Empty);hdv=hyp(D(v));weakv=abstract(he,abstract(hdv,mp(point,he)))
allv=compose(vac(Empty,v),lift(v,weakv))
he=hyp(Empty);hdu=hyp(D(u));weaku=abstract(he,abstract(hdu,mp(allv,he)))
noapp=compose(vac(Empty,u),lift(u,weaku))
NoApp=allD(u,allD(v,N(App)));assert nodes[noapp][2]==I(Empty,NoApp)
new=[export('emptyRowHasNoApplicationsFixed',(),noapp,diseq=[list(x) for x in sorted(required(noapp))])]
# Consume the real AS empty source, with its binder p=5 and domain binder w=2.
S=AND(D(r),Empty);Tgoal=AND(D(r),AND(Well,NoApp))
hs=hyp(S);er=right(hs)
rowwell=mp(call('emptyRowHasSupportedWellFixed'),er);rowempty=mp(call('emptyRowHasNoApplicationsFixed'),er)
mapS=abstract(hs,intro(neg_imp_left(hs),intro(rowwell,rowempty)))
assert nodes[mapS][2]==I(S,Tgoal)
source=call('asDomainEmptyAxiom',d,r,p,w);assert nodes[source][2]==EX(r,S)
exmap=contra(lift(r,contra(mapS)));existsrow=mp(exmap,source)
assert nodes[existsrow][2]==EX(r,Tgoal)
new.append(export('emptySupportedRowExistsFixed',(),existsrow,diseq=[list(x) for x in sorted(required(existsrow))]))
weak=mp(call('k',EX(r,Tgoal),D(c)),existsrow)
forallc=gen(c,weak);assert nodes[forallc][2]==allD(c,EX(r,Tgoal))
new.append(export('everySupportHasEmptyRowFixed',(),forallc,diseq=[list(x) for x in sorted(required(forallc))]))
cert=dict(base);cert.update(format='native-empty-supported-row-v1',templates=templates+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN,
 merged_well_sha256=WPIN,definitions={'Pair_uvp':Pair,'Empty_r':Empty,'Well_rc':Well,'App_ruv':App,'NoApp':NoApp,'SupportedEmptyRow':Tgoal},labels=other['labels'])
pout=H/'native-empty-supported-row-certificate.json';assert not pout.exists()
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;pout.write_bytes(raw)
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['check'];proved,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('drop_noapp_empty_premise','wrong_AS_witness','missing_source_guard','wrong_support_forall'):
 bad=copy.deepcopy(cert)
 if mode=='drop_noapp_empty_premise':bad['templates'][-3]['output']=NoApp
 elif mode=='wrong_AS_witness':
  rr=next(row for row in bad['templates'][-2]['proof'] if row['rule']=='CALL' and row['args'][0]=='asDomainEmptyAxiom');rr['args'][1]=[d,c,p,w]
 elif mode=='missing_source_guard':bad['templates'][-2]['disequalities']=bad['templates'][-2]['disequalities'][1:]
 else:bad['templates'][-1]['proof'][-1]['args'][0]=r
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
for ss in new:
 assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities'])
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,'merged_well_sha256':WPIN,
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'constant_guard_count':len(s['disequalities'])} for s in new},
 'negative_controls':negative,'scope':'Actual empty AS witness becomes a fully expanded empty supported row for every D-support. P/U/D/J restrictions remain separate.'}
pout=H/'native-empty-supported-row-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
