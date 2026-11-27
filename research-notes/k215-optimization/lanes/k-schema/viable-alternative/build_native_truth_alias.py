"""Truth alias local leaf; no logical arithmetic-conversion rule is added."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=HERE/'native-recursive-glue-certificate.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='509e09105eb4d4c7a7b5e36ce1482efcdd1643f34056199ab52868addf199891'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
z=T('VAR','truthAlias','z');u=I(ZERO,ZERO)
truth=identity(ZERO);assert nodes[truth][2]==u
qu=gen(z,truth)
root=mp(call('k',Q(z,u),u),qu)
assert nodes[root][2]==I(u,Q(z,u))
added=[export('truthAliasVacuity',(z,),root)]
cert={'format':'finite-native-truth-alias-v1','terms':terms,'templates':base['templates']+added,
      'roots':[s['name']for s in added],'parent_certificate_sha256':PARENT,
      'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-truth-alias-certificate.json').write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
   'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
   'parent_certificate_sha256':PARENT,'term_nodes':len(terms),'templates':len(cert['templates']),
   'new_builder_nodes':len(nodes),'added':{s['name']:{'rows':len(s['proof']),'guards':s['guards'],'disequalities':s['disequalities']}for s in added},
   'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
   'numeric_alias':{'term':u,'display':'I(NUM0,NUM0)','value':0,'justification':'4*P(0,0)=0'},
   'scope':'Symbolic U->QzU with U=I(0,0); exact numeric value0. No conversion rule added to native certificate.'}
(HERE/'native-truth-alias-generation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
