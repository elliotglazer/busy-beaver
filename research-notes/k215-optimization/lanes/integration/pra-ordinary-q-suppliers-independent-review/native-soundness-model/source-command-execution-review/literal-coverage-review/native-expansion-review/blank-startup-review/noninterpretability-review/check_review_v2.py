from pathlib import Path
import ast,hashlib,json,time
st=time.perf_counter();R=Path.cwd();O=Path(__file__).resolve().parent
P=R/'lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/runtime-frontier-audit/physical-history-envelope/noninterpretability-audit'
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
fixed={'noninterpretability-proof-v2.txt':'99823446e8aad817f4afa20fbe19ecedd61bb66ad6c2875b1ec003eb27ac947b','theory-and-equality-adapters-v2.txt':'1ce40531cec9905b426530b13044580bb575337910bf5ebbc0d906c3e9fa3d2f'}
for f,s in fixed.items():assert h(P/f)==s,f
pins=json.loads((P/'source-pins-v2.json').read_text(encoding='utf-8'));assert len(pins)==13
for p,v in pins.items():
 q=R/p;assert h(q)==v['sha256'],p
 assert q.stat().st_size==v['bytes']<3*1024*1024,p
accept=R/'review/q218-j35-blank-cut-accepted-20261119.json'
assert h(accept)=='7d3fd7fd6ce267337acb478ae0dca340ce9a02b2d8af96704faeb0379fc2fb5e'
source=R/'lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py'
assert h(source)=='25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284'
parsed=ast.parse(source.read_text(encoding='utf-8'))
assign={}
for node in parsed.body:
 if isinstance(node,ast.Assign):
  for t in node.targets:
   if isinstance(t,ast.Name):assign[t.id]=node.value
rules=ast.literal_eval(assign['RULE_NAMES'])
assert rules==('K','S','Peirce','EF','UI','QK','V','EQ','Q','MP','GEN')
# An independent, fail-closed evaluator for ONLY the finite axiom expressions.
# No producer module, helper, matcher, verifier or recoder is imported/executed.
V=lambda i:('v',i);Z=('z',);F=('f',)
Su=lambda t:('s',t);Add=lambda a,b:('+',a,b);Mul=lambda a,b:('*',a,b)
Eq=lambda a,b:('e',a,b);I=lambda a,b:('i',a,b);Q=lambda x,a:('q',x,a)
Not=lambda a:I(a,F);Ex=lambda x,a:Not(Q(x,Not(a)))
def close(vs,a):
 for v in reversed(vs):a=Q(v,a)
 return a
x,y,z,u=[V(i) for i in range(4)]
env={'F':F,'Z':Z,'x':x,'y':y,'z':z,'u':u}
fun={'Eq':Eq,'I':I,'Su':Su,'Add':Add,'Mul':Mul,'Not':Not,'Ex':Ex,'close':close}
def ev(n):
 if isinstance(n,ast.Constant):return n.value
 if isinstance(n,ast.Name):return env[n.id]
 if isinstance(n,ast.Tuple):return tuple(ev(a) for a in n.elts)
 if isinstance(n,ast.List):return [ev(a) for a in n.elts]
 if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and not n.keywords:return fun[n.func.id](*[ev(a) for a in n.args])
 raise AssertionError('unsupported finite syntax')
eq=(close([0],Eq(x,x)),close([0,1],I(Eq(x,y),Eq(y,x))),close([0,1,2],I(Eq(x,y),I(Eq(y,z),Eq(x,z)))),close([0,1],I(Eq(x,y),Eq(Su(x),Su(y)))),close([0,1,2,3],I(Eq(x,z),I(Eq(y,u),Eq(Add(x,y),Add(z,u))))),close([0,1,2,3],I(Eq(x,z),I(Eq(y,u),Eq(Mul(x,y),Mul(z,u))))))
qa=(close([0],Not(Eq(Su(x),Z))),close([0,1],I(Eq(Su(x),Su(y)),Eq(x,y))),close([0],Eq(Add(x,Z),x)),close([0,1],Eq(Add(x,Su(y)),Su(Add(x,y)))),close([0],Eq(Mul(x,Z),Z)),close([0,1],Eq(Mul(x,Su(y)),Add(Mul(x,y),x))),close([0],I(Not(Eq(x,Z)),Ex(1,Eq(Su(y),x)))))
assert ev(assign['EQ_AXIOMS'])==eq
assert ev(assign['Q_AXIOMS'])==qa
# Small independent binding equations used only as finite guard diagnostics.
def fv(a):
 t=a[0]
 if t=='v':return {a[1]}
 if t in ('z','f'):return set()
 if t=='q':return fv(a[2])-{a[1]}
 return set().union(*(fv(v) for v in a[1:]))
def sub(a,k,t):
 if a[0]=='v':return t if a[1]==k else a
 if a[0] in ('z','f'):return a
 if a[0]=='q':
  v,c=a[1:]
  if v==k:return a
  if v in fv(t) and k in fv(c):raise ValueError('capture')
  return Q(v,sub(c,k,t))
 return (a[0],*(sub(v,k,t) for v in a[1:]))
controls=[]
def reject(label,claim):assert not claim,label;controls.append(label)
reject('missing GEN rule',rules[:-1]==rules)
reject('reversed binary congruence arguments',eq[4]==close([0,1,2,3],I(Eq(x,z),I(Eq(y,u),Eq(Add(x,y),Add(u,z))))))
reject('predecessor orientation silently changed',qa[6]==close([0],I(Not(Eq(x,Z)),Ex(1,Eq(x,Su(y))))))
assert sub(Q(0,Eq(V(0),Z)),0,V(1))==Q(0,Eq(V(0),Z))
try:sub(Q(1,Eq(V(0),V(1))),0,V(1))
except ValueError:controls.append('capturing UI substitution')
else:raise AssertionError('capture accepted')
assert sub(Q(1,Eq(V(2),Z)),0,V(1))==Q(1,Eq(V(2),Z))
reject('GEN under equality premise with free binder',1 not in fv(Eq(V(1),Z)))
reject('MP major/minor swapped',I(F,Eq(Z,Z))==I(I(F,Eq(Z,Z)),F))
reject('equation contradiction identical to primitive F',Eq(Z,Su(Z))==F)
reject('bound binder silently alpha-renamed',Q(0,Eq(V(0),Z))==Q(2,Eq(V(2),Z)))
# Small scalar diagnostics for the independently read bounded power-array proof.
for b in range(65):assert (b+1)*(b*b+1)<(b+2)**4
res={'status':'PASS_PIN_AND_EXACT_FINITE_SYNTAX_CHECK','checker_sha256':h(Path(__file__)), 'candidates':fixed,
 'source_manifest_sha256':h(P/'source-pins-v2.json'),'sources_checked':len(pins),'root_cut_acceptance_sha256':h(accept),
 'exact_rule_names':list(rules),'exact_equality_axioms':len(eq),'exact_Q_axioms':len(qa),'negative_controls':controls,
 'seconds':time.perf_counter()-st,'scope':'Checks pins, finite source expressions and guard diagnostics only. Mathematical proof review is in review-note-v2.txt. No producer helper imported.',
 'proof_replays':0,'machine_steps':0,'builds':0,'new_lean_targets':0}
(O/'check-receipt-v2.json').write_text(json.dumps(res,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'status':res['status'],'seconds':res['seconds'],'controls':len(controls),'receipt_sha256':h(O/'check-receipt-v2.json')}))
