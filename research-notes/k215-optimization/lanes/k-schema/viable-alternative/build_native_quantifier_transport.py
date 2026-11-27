"""Bounded conditional universal lifting with explicit vacuity and closed GEN boundary."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=HERE/'native-implication-transport-certificate.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='4d720468e6c6ad621c5d76e4980578a7229db5358d78693479c610da19caa0d5'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
h,z,a,b,x,y=[T('VAR','conditionalForall',v)for v in['h','z','a','b','x','y']]
def discharge(hs,p):
 for hh in reversed(hs):p=abstract(hh,p)
 return p

def chain(*xs):
 t=xs[-1]
 for xx in reversed(xs[:-1]):t=I(xx,t)
 return t

# Hypotheses are object-formula premises, not an illicit context for GEN.
vh=hyp(I(h,Q(z,h)));dh=hyp(Q(z,I(h,I(a,b))));hh=hyp(h);ah=hyp(Q(z,a))
qh=mp(vh,hh)
qab=mp(mp(ax('H6',z,h,I(a,b)),qh),dh)
qb=mp(mp(ax('H6',z,a,b),ah),qab)
p=discharge([vh,dh,hh,ah],qb)
assert nodes[p][2]==chain(I(h,Q(z,h)),Q(z,I(h,I(a,b))),h,Q(z,a),Q(z,b))
added=[export('conditionalForallLift',(h,z,a,b),p)]

# Actual primitive EqVac is projected from the actual guarded Q219 bundle.
ev=neg_imp_left(ax('GATE',y,x,z))
assert nodes[ev][2]==I(E(y,x),Q(z,E(y,x)))
added.append(export('primitiveEqualityVacuity',(x,y,z),ev,[(z,x),(z,y)]))
lifted=mp(call('conditionalForallLift',E(y,x),z,a,b),call('primitiveEqualityVacuity',x,y,z))
assert nodes[lifted][2]==chain(Q(z,I(E(y,x),I(a,b))),E(y,x),Q(z,a),Q(z,b))
added.append(export('primitiveEqualityForallLift',(x,y,z,a,b),lifted,[(z,x),(z,y)]))
cert={'format':'finite-native-quantifier-transport-v1','terms':terms,'templates':base['templates']+added,
      'roots':['conditionalForallLift','primitiveEqualityForallLift'],
      'parent_certificate_sha256':PARENT,'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode()
out=HERE/'native-quantifier-transport-certificate.json';out.write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
   'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
   'parent_certificate_sha256':PARENT,'term_nodes':len(terms),'templates':len(cert['templates']),
   'new_builder_nodes':len(nodes),'added':{s['name']:{'rows':len(s['proof']),'guards':s['guards'],'disequalities':s['disequalities']}for s in added},
   'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
   'scope':'Exact universal transport with explicit vacuity, and primitive-E conditional lifting under a distinct quantified label. No GEN of an assumed formula, E-substitution, all-formula alpha or expanded proof tree.'}
(HERE/'native-quantifier-transport-generation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
