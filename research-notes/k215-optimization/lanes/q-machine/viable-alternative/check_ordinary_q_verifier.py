"""Small independent ordinary-Q verifier checks; no refutation is invented."""
from pathlib import Path
import hashlib, importlib.util, json, sys
from datetime import datetime, timezone
H=Path(__file__).resolve().parent
P=H.parents[2]/'lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py'
raw=P.read_bytes();assert hashlib.sha256(raw).hexdigest()=='25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284'
s=importlib.util.spec_from_file_location('ordinary_q_review',P);m=importlib.util.module_from_spec(s);sys.modules[s.name]=m;s.loader.exec_module(m)
V,E,I,Q,F=m.V,m.Eq,m.I,m.Q,m.F
checks=[]
def run(name,rows,valid):
 fs=m.fields(rows)
 try:r=m.verify_fields(fs,require_refutation=False)
 except m.Invalid:
  assert not valid,name
 else:
  assert valid,name
  try:m.verify_fields(fs)
  except m.Invalid:pass
  else:raise AssertionError(('default accepted theorem prefix',name))
 checks.append({'name':name,'accepted_prefix':valid,'default_refutation_accepted':False})
def ui(a,x,t,b):
 ts=m.term_tokens(t);return [(4,I(Q(x,a),b),[len(ts)]+ts)]
a=Q(1,Q(0,E(V(0),V(1))))
run('nested-shadow-allows-vacuous-conflict',ui(a,0,V(1),a),True)
a=I(E(V(0),V(2)),Q(1,E(V(0),V(1))))
b=I(E(V(1),V(2)),Q(1,E(V(1),V(1))))
run('capture-in-second-implication-child',ui(a,0,V(1),b),False)
a=Q(1,E(V(2),V(1)))
run('unused-x-permits-term-with-binder-name',ui(a,0,V(1),a),True)
a=Q(0,E(V(0),V(1)));b=Q(0,E(V(2),V(1)))
run('shadowed-binder-body-must-stay-identical',ui(a,0,V(2),b),False)
t=m.Mul(V(3),V(4));a=E(m.Add(V(0),m.Su(V(1))),m.Mul(V(0),V(2)))
b=E(m.Add(t,m.Su(V(1))),m.Mul(t,V(2)))
run('compound-term-repeated-substitution',ui(a,0,t,b),True)
bad=E(m.Add(t,m.Su(V(1))),m.Mul(V(0),V(2)))
run('one-occurrence-left-unsubstituted',ui(a,0,t,bad),False)
run('UI-target-wrong-formula-constructor',ui(a,0,t,F),False)
A=E(V(0),V(1));B=E(V(1),V(2))
run('K-repeated-metavariable-is-literal',[(0,I(A,I(B,B)))],False)
run('K-correct-repeated-metavariable',[(0,I(A,I(B,A)))] ,True)
for i,a in enumerate(m.EQ_AXIOMS):run('exact-EQ-'+str(i),[(7,a,[i])],True)
for i,a in enumerate(m.Q_AXIOMS):run('exact-Q-'+str(i),[(8,a,[i])],True)
a=m.EQ_AXIOMS[1]
run('finite-EQ-closure-order-not-interchangeable',[(7,Q(1,Q(0,a[2][2])),[1])],False)
run('EQ-negative-index',[(7,m.EQ_AXIOMS[0],[-1])],False)
run('GEN-negative-reference',[(3,I(F,F)),(10,Q(0,I(F,F)),[-1,0])],False)
ts=m.term_tokens(V(2))
run('UI-extra-annotation-after-term',[(4,I(Q(0,A),E(V(2),V(1))),[len(ts)]+ts+[0])],False)
for name,fs in [('bool-is-not-natural',[True]),('trailing',[1]+m.record(3,I(F,F))+[0]),('truncated-typed-term',[1,7,4,3,2,3,0,1,0])]:
 try:m.verify_fields(fs,False)
 except m.Invalid:pass
 else:raise AssertionError(name)
 checks.append({'name':name,'accepted_prefix':False,'default_refutation_accepted':False})
def nodes(t):return 1+sum(nodes(x) for x in t[1:] if isinstance(x,tuple)) if isinstance(t,tuple) else 1
fixed=sum(nodes(a) for a in m.EQ_AXIOMS+m.Q_AXIOMS)+sum(nodes(a) for a in m.SCHEMAS)
assert fixed<512
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'PASS_TARGETED_INDEPENDENT_CHECKS','source_sha256':hashlib.sha256(raw).hexdigest(),'cases':checks,'fixed_EQ_Q_and_schema_syntax_nodes':fixed,'accepted_refutations':0,'scope':'Supplement to source-level review; no kernel proof or full Q-to-native compiler.'}
path=H/'ordinary-q-verifier-independent-diagnostics.json';assert not path.exists();data=(json.dumps(out,indent=2)+'\n').encode();path.write_bytes(data)
print(json.dumps({'checks':len(checks),'fixed_nodes':fixed,'receipt_sha256':hashlib.sha256(data).hexdigest()}))
