"""One fixed native prerequisite: Ex_x Q_u(R(a,u)->R(x,u))."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
from collections import Counter
import ast,hashlib,json
H=Path(__file__).resolve().parent
parent=H/'native-r-only-library-q218.json'
PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py'
assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
module=ast.parse(builder.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
a,x,u=[T('VAR','asDomain',s) for s in ('a','x','u')]
e=E(a,x);left=R(a,u);right=R(x,u);body=I(left,right);domain=Q(u,body)
# H3's stored parameter order is (source, test, target), i.e. (a,u,x).
h3=node('H3',(a,u,x),I(left,I(e,right)))
pointwise=mp(call('exchange',left,e,right),h3)
assert nodes[pointwise][2]==I(e,body)
# EqVac is E(y,x)->Q_z E(y,x), hence actual parameters (x,a,u).
eqvac=call('primitiveEqualityVacuity',x,a,u)
transport=compose(eqvac,lift(u,pointwise))
assert nodes[transport][2]==I(e,domain)
# Existential monotonicity by two contrapositives and universal distribution.
exists_arrow=contra(lift(x,contra(transport)))
assert nodes[exists_arrow][2]==I(EX(x,e),EX(x,domain))
result=mp(exists_arrow,ax('H5',x,a))
assert nodes[result][2]==EX(x,domain)
witness=gen(u,identity(left))
assert nodes[witness][2]==Q(u,I(left,left))
new=[export('asDomainContainsParameter',(a,u),witness),
     export('asDomainEqualityWitnessTransport',(a,x,u),transport,[[u,a],[u,x],[a,x]]),
     export('asDomainNonempty',(a,x,u),result,[[u,a],[u,x],[a,x]])]
cert={'format':'native-as-domain-nonempty-v1','terms':terms,'templates':base['templates']+new,
      'roots':[s['name'] for s in new],'source_pin':base['source_pin'],
      'parent_certificate_sha256':PIN,'meaning':base['meaning'],
      'scope':'Only D_a nonemptiness, not delta_Q arithmetic nonemptiness.'}
p=H/'native-as-domain-nonempty-certificate.json'
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576 and not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'GENERATED_CLOSED_NATIVE_DA_NONEMPTY',
'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(cert['templates']),
'new_rows':{s['name']:len(s['proof']) for s in new},'new_rules':dict(Counter(r['rule'] for s in new for r in s['proof'])),
'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
'no_delta_q_claim':True,'independent_review':'pending'}
p=H/'native-as-domain-nonempty-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
