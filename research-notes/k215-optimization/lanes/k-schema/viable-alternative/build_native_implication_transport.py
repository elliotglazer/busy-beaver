"""One bounded implication/negation transport extension; no proof-tree expansion."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=W/'lanes/equality-seed/full-q-n-calculus/native-atom-slots-certificate.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='e89ed5a5aac76e4b6a8a65129070e6054a15b3c1bdb874be20105df8d5fa44a7'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
h,a,aa,b,bb=[T('VAR','conditionalImplication',v)for v in['h','a','a_prime','b','b_prime']]

def discharge(hypotheses,p):
 for q in reversed(hypotheses):p=abstract(q,p)
 return p

def chain(*xs):
 ans=xs[-1]
 for x in reversed(xs[:-1]):ans=I(x,ans)
 return ans

# p : H -> (A' -> A), q : H -> (B -> B').
# Under H, A->B and A', derive B' by q h (f (p h a')).
premiseA=I(h,I(aa,a));premiseB=I(h,I(b,bb))
ph=hyp(premiseA);qh=hyp(premiseB);hh=hyp(h);fh=hyp(I(a,b));ah=hyp(aa)
toA=mp(mp(ph,hh),ah);toB=mp(fh,toA);toBp=mp(mp(qh,hh),toB)
forward=discharge([ph,qh,hh,fh,ah],toBp)
assert nodes[forward][2]==chain(premiseA,premiseB,h,I(a,b),aa,bb)
added=[export('conditionalImplicationForward',(h,a,aa,b,bb),forward)]
reverse=call('conditionalImplicationForward',h,aa,a,bb,b)
assert nodes[reverse][2]==chain(I(h,I(a,aa)),I(h,I(bb,b)),h,I(aa,bb),a,b)
added.append(export('conditionalImplicationReverse',(h,a,aa,b,bb),reverse))

# Negation is the fixed false code, so this is the same implication rule
# with B=B'=F and the closed identity F->F, lifted by K under H.
pn=hyp(premiseA)
falseIdentity=identity(F)
underH=mp(call('k',I(F,F),h),falseIdentity)
negation=abstract(pn,mp(mp(call('conditionalImplicationForward',h,a,aa,F,F),pn),underH))
assert nodes[negation][2]==chain(premiseA,h,N(a),N(aa))
added.append(export('conditionalNegationForward',(h,a,aa),negation))
negativeReverse=call('conditionalNegationForward',h,aa,a)
assert nodes[negativeReverse][2]==chain(I(h,I(a,aa)),h,N(aa),N(a))
added.append(export('conditionalNegationReverse',(h,a,aa),negativeReverse))
cert={'format':'finite-native-implication-transport-v1','terms':terms,'templates':base['templates']+added,
      'roots':[s['name']for s in added],'parent_certificate_sha256':PARENT,
      'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode()
out=HERE/'native-implication-transport-certificate.json';out.write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
   'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
   'parent_certificate_sha256':PARENT,'term_nodes':len(terms),'templates':len(cert['templates']),
   'new_builder_nodes':len(nodes),'roots':{s['name']:{'rows':len(s['proof']),'guards':s['guards'],'disequalities':s['disequalities']}for s in added},
   'new_rules':sorted({row['rule']for s in added for row in s['proof']}),
   'scope':'Conditional implication/negation transport only. Producer checks are not independent replay. No full formula alpha, proof expansion, kernel, internal arithmetic or TM result.'}
(HERE/'native-implication-transport-generation.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
