"""Concrete R-only UI and the AS empty-witness matrix, compact native proof."""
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
a=T('VAR','ASEmpty','a');x=T('VAR','ASEmpty','x');u=T('VAR','ASEmpty','u')
left=R(a,u);right=R(x,u);targetleft=R(a,x);targetright=R(x,x)
A=I(left,right);B=I(targetleft,targetright);D=Q(u,A);e=E(x,u)
backleft=call('rAtomSecondReverse',u,x,a)
fwdright=call('rAtomSecondForward',u,x,x)
transport=mp(mp(call('conditionalImplicationForward',e,left,targetleft,right,targetright),backleft),fwdright)
assert nodes[transport][2]==I(e,I(A,B))
exchange_input=mp(call('exchange',e,A,B),transport)
vleft=call('primitiveMembershipVacuity',a,x,u)
vright=call('primitiveMembershipVacuity',x,x,u)
vB=mp(mp(call('implicationVacuityQuantifiedAntecedent',u,targetleft,targetright),gen(u,vleft)),vright)
assert nodes[vB][2]==I(B,Q(u,B))
ui=mp(mp(call('nativeSpecializationQuantifiedInputs',u,x,A,B),gen(u,exchange_input)),gen(u,vB))
assert nodes[ui][2]==I(D,B)
guards=[[a,x],[a,u],[x,u]]
new=[export('asDomainSelfTestInstance',(a,x,u),ui,diseq=guards)]
# An explicit closed natural-deduction abbreviation is fully discharged.
hD=hyp(D);hR=hyp(targetleft)
hRR=mp(mp(ui,hD),hR)
absurd=mp(call('nativeIrreflexivityPositiveLabel',x),hRR)
empty_matrix=gen(x,abstract(hD,abstract(hR,absurd)))
assert nodes[empty_matrix][2]==Q(x,I(D,I(targetleft,F)))
new.append(export('asEmptyAtParameterMatrix',(a,x,u),empty_matrix,diseq=guards+[[x,ZERO]]))
contains=gen(u,identity(R(a,u)))
new.append(export('asEmptyParameterInDomain',(a,u),contains))
c=dict(base);c.update(format='native-as-empty-witness-matrix-v1',templates=base['templates']+new,
 roots=[s['name'] for s in new],parent_certificate_sha256=PIN)
out=H/'native-as-empty-witness-matrix-certificate.json';assert not out.exists()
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
for mode in ('missing_ui_freshness','missing_irr_guard','wrong_quantifier','wrong_ui_target'):
 bad=copy.deepcopy(c)
 if mode=='missing_ui_freshness':bad['templates'][-3]['disequalities']=[]
 elif mode=='missing_irr_guard':bad['templates'][-2]['disequalities']=guards
 elif mode=='wrong_quantifier':bad['templates'][-2]['proof'][-1]['args'][0]=u
 else:bad['templates'][-3]['output']=I(D,left)
 try:env['check'](bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW',
 'parent_sha256':PIN,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),
 'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in new},
 'negative_controls':negative,'scope':'Concrete self-test UI and empty-at-a matrix with domain membership; full existential AS empty axiom is not yet serialized.'}
out=H/'native-as-empty-witness-matrix-check.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
