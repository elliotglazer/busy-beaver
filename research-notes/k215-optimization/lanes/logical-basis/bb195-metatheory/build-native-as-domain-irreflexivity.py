"""Restrict the pending native IRR proof to the exact AS parameter domain."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-irreflexivity-r00-certificate.json'
PIN='e7734b521018f47b251b4105a8fccee2b9b741491b50c65997b509781237beb3'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py'
assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
a=T('VAR','ASIRR','a');x=T('VAR','ASIRR','x');u=T('VAR','ASIRR','u')
D=Q(u,I(R(a,u),R(x,u)));neg=I(R(x,x),F)
p=mp(call('k',neg,D),call('nativeIrreflexivityPositiveLabel',x));p=gen(x,p)
assert nodes[p][2]==Q(x,I(D,neg))
s=export('asDomainIrreflexivity',(a,x,u),p)
s['disequalities']=[[x,ZERO],[a,x],[a,u],[x,u]]
assert len(s['proof'])==4
c=dict(base);c.update(format='native-as-domain-irreflexivity-r00-v1',templates=base['templates']+[s],
 roots=base['roots']+[s['name']],parent_certificate_sha256=PIN)
out=H/'native-as-domain-irreflexivity-certificate.json';assert not out.exists()
raw=(json.dumps(c,separators=(',',':'))+'\n').encode();assert len(raw)<1048576
out.write_bytes(raw)
# Reuse the exact versioned alias reader's declarations, not its test runner.
reader=H/'check-native-irreflexivity-r00.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
proved,sizes,depths,counts=env['check'](c)
negatives=[]
for mode in ('wrong_domain','missing_nonzero_guard','wrong_generalization'):
 bad=copy.deepcopy(c);ss=bad['templates'][-1]
 if mode=='wrong_domain':ss['output']=neg
 elif mode=='missing_nonzero_guard':ss['disequalities']=ss['disequalities'][1:]
 else:ss['proof'][-1]['args'][0]=u
 try:env['check'](bad)
 except (AssertionError,KeyError,IndexError):negatives.append(mode)
 else:raise AssertionError(mode)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_ALIAS_AND_SUPPLIER_INDEPENDENT_REVIEW',
 'parent_sha256':PIN,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),
 'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'root':s['name'],'new_compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],
 'primitive_tree_depth':depths[s['name']],'negative_controls':negatives,
 'scope':'Exact restricted AS IRR only; no empty, adjunction or arithmetic domain theorem.'}
out=H/'native-as-domain-irreflexivity-check.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
