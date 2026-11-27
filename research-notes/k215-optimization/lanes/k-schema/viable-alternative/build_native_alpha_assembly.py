"""Compact local alpha assembly with explicit quantified proof premises."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=HERE/'native-exists-elim-certificate.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='fa7a109b1575b77937553d2f3a84a6f1dcf6ead49aa3792b1da075d6afe04468'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
x,y,a,b=[T('VAR','explicitAlphaAssembly',v)for v in['x','y','a','b']]
def discharge(hs,p):
 for h in reversed(hs):p=abstract(h,p)
 return p

def chain(*xs):
 r=xs[-1]
 for xx in reversed(xs[:-1]):r=I(xx,r)
 return r

# The caller produces p by GEN_x of a CLOSED exchanged transport proof.
e=E(y,x)
p=hyp(Q(x,I(a,I(e,b))));v=hyp(Q(x,I(b,Q(x,b))));qa=hyp(Q(x,a))
qeb=forall_mp(x,qa,p)
out=mp(mp(mp(call('existsElimQuantifiedVacuity',x,e,b),v),qeb),ax('H5',x,y))
root=discharge([p,v,qa],out)
assert nodes[root][2]==chain(Q(x,I(a,I(e,b))),Q(x,I(b,Q(x,b))),Q(x,a),b)
added=[export('nativeSpecializationQuantifiedInputs',(x,y,a,b),root)]

# This is valid even x=y; the stronger input is then required of the caller.
p=hyp(Q(x,I(a,Q(y,a))));qa=hyp(Q(x,a))
qxqy=forall_mp(x,qa,p)
qyqx=mp(ax('H2',x,y,a),qxqy)
root=discharge([p,qa],qyqx)
assert nodes[root][2]==chain(Q(x,I(a,Q(y,a))),Q(x,a),Q(y,Q(x,a)))
added.append(export('quantifierVacuityQuantifiedInput',(x,y,a),root))

# A CLOSED specialization theorem must be generalized separately at y.
p=hyp(Q(x,I(a,Q(y,a))));q=hyp(Q(y,I(Q(x,a),b)));qa=hyp(Q(x,a))
qyqa=mp(mp(call('quantifierVacuityQuantifiedInput',x,y,a),p),qa)
qyb=forall_mp(y,qyqa,q)
root=discharge([p,q,qa],qyb)
assert nodes[root][2]==chain(Q(x,I(a,Q(y,a))),Q(y,I(Q(x,a),b)),Q(x,a),Q(y,b))
added.append(export('nativeAlphaLiftQuantifiedInputs',(x,y,a,b),root))

cert={'format':'finite-native-alpha-assembly-v1','terms':terms,'templates':base['templates']+added,
      'roots':[s['name']for s in added],'parent_certificate_sha256':PARENT,
      'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-alpha-assembly-certificate.json').write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
   'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
   'parent_certificate_sha256':PARENT,'term_nodes':len(terms),'templates':len(cert['templates']),
   'new_builder_nodes':len(nodes),'added':{s['name']:{'rows':len(s['proof']),'guards':s['guards'],'disequalities':s['disequalities']}for s in added},
   'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
   'scope':'Three local assembly roots with explicit quantified inputs. No new GEN, no substitution or proof-input axiom, no recursive compiler or kernel claim.'}
(HERE/'native-alpha-assembly-generation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
