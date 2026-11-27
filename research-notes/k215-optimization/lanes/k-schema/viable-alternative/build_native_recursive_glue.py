"""Compact recursive glue from the independently checked atomic branch."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=HERE/'native-r-atom-transport-certificate.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='90011232fdfe4d88b0d0c7fa76abc05cd0374e1eb05e193a1b9e7546acbd3771'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
h,z,a,b,c=[T('VAR','recursiveGlue',v)for v in['h','z','a','b','c']]
def discharge(hs,p):
 for hh in reversed(hs):p=abstract(hh,p)
 return p

def chain(*xs):
 r=xs[-1]
 for xx in reversed(xs[:-1]):r=I(xx,r)
 return r

ab=hyp(I(a,b));bv=hyp(I(b,Q(z,b)));qba=hyp(Q(z,I(b,a)));ha=hyp(a)
qb=mp(bv,mp(ab,ha));qa=forall_mp(z,qb,qba)
root=discharge([ab,bv,qba,ha],qa)
assert nodes[root][2]==chain(I(a,b),I(b,Q(z,b)),Q(z,I(b,a)),a,Q(z,a))
added=[export('vacuityThroughRetract',(z,a,b),root)]

ab=hyp(I(a,b));hbc=hyp(I(h,I(b,c)));hh=hyp(h);ha=hyp(a)
out=mp(mp(hbc,hh),mp(ab,ha));root=discharge([ab,hbc,hh,ha],out)
assert nodes[root][2]==chain(I(a,b),I(h,I(b,c)),h,a,c)
added.append(export('conditionalPrecompose',(h,a,b,c),root))
bc=hyp(I(b,c));hab=hyp(I(h,I(a,b)));hh=hyp(h);ha=hyp(a)
out=mp(bc,mp(mp(hab,hh),ha));root=discharge([bc,hab,hh,ha],out)
assert nodes[root][2]==chain(I(b,c),I(h,I(a,b)),h,a,c)
added.append(export('conditionalPostcompose',(h,a,b,c),root))

root=mp(call('k',I(a,a),h),identity(a))
assert nodes[root][2]==I(h,I(a,a))
added.append(export('conditionalIdentity',(h,a),root))
hf=hyp(F);root=abstract(hf,explode(hf,Q(z,F)))
assert nodes[root][2]==I(F,Q(z,F))
added.append(export('falsityVacuity',(z,),root))

cert={'format':'finite-native-recursive-glue-v1','terms':terms,'templates':base['templates']+added,
      'roots':[s['name']for s in added],'parent_certificate_sha256':PARENT,
      'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-recursive-glue-certificate.json').write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
   'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
   'parent_certificate_sha256':PARENT,'term_nodes':len(terms),'templates':len(cert['templates']),
   'new_builder_nodes':len(nodes),'added':{s['name']:{'rows':len(s['proof']),'guards':s['guards'],'disequalities':s['disequalities']}for s in added},
   'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
   'scope':'Five finite local gluing lemmas; explicit quantified reverse premise in retract. No new GEN, unrestricted substitution, modal-4 rule or recursive compiler.'}
(HERE/'native-recursive-glue-generation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
