"""Direct neighborhood equivalence axioms, with no primitive-E elimination."""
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
def iff(a,b):return AND(I(a,b),I(b,a))
def neighborhood(a,b,q):return AND(Q(q,iff(R(a,q),R(b,q))),Q(q,iff(R(q,a),R(q,b))))
def aright(p):return dne(neg_imp_right(p))
def aintro(p,q):
 a,b=nodes[p][2],nodes[q][2];h=hyp(I(a,N(b)))
 return abstract(h,mp(mp(h,p),q))
a,b,c,q=[T('VAR','neighborhoodEquivalence',v)for v in['a','b','c','q']]
added=[]
refl=aintro(identity(a),identity(a))
added.append(export('iffReflexiveNative',(a,),refl))
h=hyp(iff(a,b));sym=abstract(h,aintro(aright(h),neg_imp_left(h)))
added.append(export('iffSymmetricNative',(a,b),sym))
h=hyp(iff(a,b));k=hyp(iff(b,c))
out=aintro(compose(neg_imp_left(h),neg_imp_left(k)),compose(aright(k),aright(h)))
tr=abstract(h,abstract(k,out))
added.append(export('iffTransitiveNative',(a,b,c),tr))

refn=aintro(gen(q,call('iffReflexiveNative',R(a,q))),gen(q,call('iffReflexiveNative',R(q,a))))
assert nodes[refn][2]==neighborhood(a,a,q)
added.append(export('neighborhoodReflexiveNative',(a,q),refn))
h=hyp(neighborhood(a,b,q));left=neg_imp_left(h);right=aright(h)
l=forall_mp(q,left,gen(q,call('iffSymmetricNative',R(a,q),R(b,q))))
r=forall_mp(q,right,gen(q,call('iffSymmetricNative',R(q,a),R(q,b))))
out=abstract(h,aintro(l,r))
assert nodes[out][2]==I(neighborhood(a,b,q),neighborhood(b,a,q))
added.append(export('neighborhoodSymmetricNative',(a,b,q),out))
h=hyp(neighborhood(a,b,q));k=hyp(neighborhood(b,c,q))
l=forall_mp(q,neg_imp_left(k),forall_mp(q,neg_imp_left(h),gen(q,call('iffTransitiveNative',R(a,q),R(b,q),R(c,q)))))
r=forall_mp(q,aright(k),forall_mp(q,aright(h),gen(q,call('iffTransitiveNative',R(q,a),R(q,b),R(q,c)))))
out=abstract(h,abstract(k,aintro(l,r)))
assert nodes[out][2]==I(neighborhood(a,b,q),I(neighborhood(b,c,q),neighborhood(a,c,q)))
added.append(export('neighborhoodTransitiveNative',(a,b,c,q),out))
cert={'format':'finite-native-neighborhood-equivalence-v1','terms':terms,'templates':base['templates']+added,
 'roots':[s['name']for s in added][3:],'parent_certificate_sha256':PARENT,'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-neighborhood-equivalence.json').write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
 'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
 'templates':len(cert['templates']),'term_nodes':len(terms),'builder_nodes':len(nodes),
 'root_rows':{s['name']:len(s['proof'])for s in added},'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
 'scope':'Direct R-only neighborhood reflexivity/symmetry/transitivity. No E->N reverse, logical equality rule or UI dependency.'}
(HERE/'native-neighborhood-equivalence-generation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
