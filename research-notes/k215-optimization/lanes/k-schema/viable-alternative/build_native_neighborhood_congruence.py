"""Finite seriality and self-instantiation assembly; no new native rule."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=HERE/'native-r-only-local-library.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)

a,b,c,d,q=[T('VAR','neighborhoodCongruence',v)for v in['a','b','c','d','q']]
def iff(a,b):return AND(I(a,b),I(b,a))
def neighborhood(a,b,q):return AND(Q(q,iff(R(a,q),R(b,q))),Q(q,iff(R(q,a),R(q,b))))
def aright(p):return dne(neg_imp_right(p))
def apps(p,*xs):
 for x in xs:p=mp(p,x)
 return p
# Fixed pointwise biconditional projection, generalized only after discharge.
u,v=T('VAR','iffProjection','u'),T('VAR','iffProjection','v')
h=hyp(iff(u,v));proj=abstract(h,neg_imp_left(h))
added=[export('iffForwardProjection',(u,v),proj)]

def spec_imp(first,second,target,slot):
 # All source q occurrences are in the selected R slot.
 if slot=='second':
  A,B=R(first,q),R(second,q);AA,BB=R(first,target),R(second,target)
  rev=call('rAtomSecondReverse',q,target,first)
  fwd=call('rAtomSecondForward',q,target,second)
  va=call('primitiveMembershipVacuity',first,target,q)
  vb=call('primitiveMembershipVacuity',second,target,q)
 else:
  A,B=R(q,first),R(q,second);AA,BB=R(target,first),R(target,second)
  rev=call('rAtomFirstReverse',q,target,first)
  fwd=call('rAtomFirstForward',q,target,second)
  va=call('primitiveMembershipVacuity',target,first,q)
  vb=call('primitiveMembershipVacuity',target,second,q)
 old,new=I(A,B),I(AA,BB);h=E(target,q)
 transport=apps(call('conditionalImplicationForward',h,A,AA,B,BB),rev,fwd)
 vac=apps(call('implicationVacuityQuantifiedAntecedent',q,AA,BB),gen(q,va),vb)
 swapped=mp(call('exchange',h,old,new),transport)
 out=apps(call('nativeSpecializationQuantifiedInputs',q,target,old,new),gen(q,swapped),gen(q,vac))
 assert nodes[out][2]==I(Q(q,old),new)
 return out

h=hyp(neighborhood(a,b,q))
proj=forall_mp(q,neg_imp_left(h),gen(q,call('iffForwardProjection',R(a,q),R(b,q))))
row=abstract(h,mp(spec_imp(a,b,c,'second'),proj))
assert nodes[row][2]==I(neighborhood(a,b,q),I(R(a,c),R(b,c)))
added.append(export('neighborhoodRowCongruence',(a,b,c,q),row,[(q,a),(q,b),(q,c)]))

h=hyp(neighborhood(c,d,q))
proj=forall_mp(q,aright(h),gen(q,call('iffForwardProjection',R(q,c),R(q,d))))
col=abstract(h,mp(spec_imp(c,d,b,'first'),proj))
assert nodes[col][2]==I(neighborhood(c,d,q),I(R(b,c),R(b,d)))
added.append(export('neighborhoodColumnCongruence',(b,c,d,q),col,[(q,b),(q,c),(q,d)]))

hab=hyp(neighborhood(a,b,q));hcd=hyp(neighborhood(c,d,q));rac=hyp(R(a,c))
rbc=mp(mp(call('neighborhoodRowCongruence',a,b,c,q),hab),rac)
rbd=mp(mp(call('neighborhoodColumnCongruence',b,c,d,q),hcd),rbc)
out=abstract(hab,abstract(hcd,abstract(rac,rbd)))
assert nodes[out][2]==I(neighborhood(a,b,q),I(neighborhood(c,d,q),I(R(a,c),R(b,d))))
added.append(export('neighborhoodBinaryCongruence',(a,b,c,d,q),out,[(q,a),(q,b),(q,c),(q,d)]))
cert={'format':'finite-native-neighborhood-congruence-v1','terms':terms,'templates':base['templates']+added,
 'roots':[s['name']for s in added][1:],'parent_certificate_sha256':PARENT,'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-neighborhood-congruence.json').write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
 'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
 'templates':len(cert['templates']),'term_nodes':len(terms),'builder_nodes':len(nodes),
 'root_rows':{s['name']:len(s['proof'])for s in added},'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
 'scope':'Exact direct N-congruence for R with fresh probe only; all source argument coincidences allowed. Uses accepted92 distinct-variable specialization, not pending UI helper.'}
(HERE/'native-neighborhood-congruence-generation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
