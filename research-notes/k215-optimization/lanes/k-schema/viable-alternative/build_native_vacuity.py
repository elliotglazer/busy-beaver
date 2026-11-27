"""Compact negation/implication vacuity with explicit quantified input premises."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=HERE/'native-quantifier-transport-certificate.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='5f6317e685a775b0dc935c7a979d7634ec7ebc9df7eb14e17fc65c246a0476e7'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
x,a,b=[T('VAR','structuralVacuity',v)for v in['x','a','b']]
def discharge(hs,p):
 for h in reversed(hs):p=abstract(h,p)
 return p

def chain(*xs):
 r=xs[-1]
 for xx in reversed(xs[:-1]):r=I(xx,r)
 return r

# Qx(A -> Qx A) is explicitly an object-formula premise. It is not obtained
# by applying GEN to an assumed proof A -> Qx A.
quantVac=Q(x,I(a,Q(x,a)))
qh=hyp(quantVac);na=hyp(N(a))
# This contraposition theorem is CLOSED before GEN.
qc=gen(x,contra_theorem(a,Q(x,a)))
qrev=forall_mp(x,qh,qc)
# H1 gives not A -> Qx not Qx A after double-negation elimination.
inner=Q(x,N(Q(x,a)))
modal=compose(contra(ax('H1',x,a)),dne_theorem(inner))
qna=forall_mp(x,mp(modal,na),qrev)
negroot=discharge([qh,na],qna)
assert nodes[negroot][2]==chain(quantVac,N(a),Q(x,N(a)))
added=[export('negationVacuityQuantifiedInput',(x,a),negroot)]

# Implication vacuity: quantify the antecedent's supplied vacuity theorem,
# retain B->Qx B as a separate explicit input. Both may later be supplied
# from closed structural proofs.
qa=hyp(quantVac);hb=hyp(I(b,Q(x,b)));ab=hyp(I(a,b));aa=hyp(a)
C=Q(x,I(a,b))
# A branch: B then Qx B, then lift the CLOSED K theorem B -> (A -> B).
left=mp(lift(x,call('k',b,a)),mp(hb,mp(ab,aa)))
leftArrow=abstract(aa,left)
# not A branch: use the just-exported negation rule, then lift CLOSED explosion.
na=hyp(N(a));qna=mp(mp(call('negationVacuityQuantifiedInput',x,a),qa),na)
na0=hyp(N(a));a0=hyp(a)
notArrow=discharge([na0,a0],explode(mp(na0,a0),b))
right=mp(lift(x,notArrow),qna);rightArrow=abstract(na,right)
# Finite classical case split, still under qa,hb,ab; no GEN in this split.
nc=hyp(N(C));derivedNa=mp(mp(contra_theorem(a,C),leftArrow),nc)
cval=mp(rightArrow,derivedNa);absurd=mp(nc,cval)
joined=dne(abstract(nc,absurd))
impRoot=discharge([qa,hb,ab],joined)
assert nodes[impRoot][2]==chain(quantVac,I(b,Q(x,b)),I(a,b),Q(x,I(a,b)))
added.append(export('implicationVacuityQuantifiedAntecedent',(x,a,b),impRoot))

cert={'format':'finite-native-structural-vacuity-v1','terms':terms,'templates':base['templates']+added,
      'roots':[s['name']for s in added],'parent_certificate_sha256':PARENT,
      'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-structural-vacuity-certificate.json').write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
   'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
   'parent_certificate_sha256':PARENT,'term_nodes':len(terms),'templates':len(cert['templates']),
   'new_builder_nodes':len(nodes),'added':{s['name']:{'rows':len(s['proof']),'guards':s['guards'],'disequalities':s['disequalities']}for s in added},
   'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
   'scope':'Ordinary native theorem schemas with explicit quantified vacuity input. No proof-input axiom, open GEN, primitive substitution, expanded proof tree, kernel or internal arithmetic claim.'}
(HERE/'native-structural-vacuity-generation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
