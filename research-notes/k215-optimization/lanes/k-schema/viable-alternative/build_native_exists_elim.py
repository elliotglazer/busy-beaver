"""Compact fresh-result existential elimination, after checked vacuity roots."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=HERE/'native-structural-vacuity-certificate.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='2dce84e291e0de10d8d72ac75fa7b7bc4bd9fa18d13539deb6d9c3c497484b47'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
x,a,b=[T('VAR','explicitExistsElim',v)for v in['x','a','b']]
def discharge(hs,p):
 for h in reversed(hs):p=abstract(h,p)
 return p

def chain(*xs):
 r=xs[-1]
 for xx in reversed(xs[:-1]):r=I(xx,r)
 return r

v=hyp(Q(x,I(b,Q(x,b))))
p=hyp(Q(x,I(a,b)));q=hyp(EX(x,a));nb=hyp(N(b))
qnb=mp(mp(call('negationVacuityQuantifiedInput',x,b),v),nb)
# GEN acts on a closed contraposition theorem, never on p or an input hv.
qcontra=forall_mp(x,p,gen(x,contra_theorem(a,b)))
qna=forall_mp(x,qnb,qcontra)
absurd=mp(q,qna)
conclusion=dne(abstract(nb,absurd))
root=discharge([v,p,q],conclusion)
assert nodes[root][2]==chain(Q(x,I(b,Q(x,b))),Q(x,I(a,b)),EX(x,a),b)
added=[export('existsElimQuantifiedVacuity',(x,a,b),root)]
cert={'format':'finite-native-exists-elim-v1','terms':terms,'templates':base['templates']+added,
      'roots':[s['name']for s in added],'parent_certificate_sha256':PARENT,
      'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-exists-elim-certificate.json').write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
   'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
   'parent_certificate_sha256':PARENT,'term_nodes':len(terms),'templates':len(cert['templates']),
   'new_builder_nodes':len(nodes),'added':{s['name']:{'rows':len(s['proof']),'guards':s['guards'],'disequalities':s['disequalities']}for s in added},
   'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
   'scope':'Explicit quantified-target-vacuity, universal implication and existential premise. No open GEN, proof-input axiom, substitution primitive, expanded tree or kernel claim.'}
(HERE/'native-exists-elim-generation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
