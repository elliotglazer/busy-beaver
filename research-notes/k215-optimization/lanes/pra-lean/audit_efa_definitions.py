from pathlib import Path
from datetime import datetime,timezone
import json,re,hashlib
B=Path('.').resolve();H=B/'lanes/pra-lean';D=B/'lanes/efa-lean/DeclarationDefinitions.txt';E=B/'lanes/efa-lean/EndpointDeclarations.txt'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(D)=='7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe'
assert sha(E)=='99200d83d9b0d71ba6f28e32bb49668ae66122ed16f05602cb9f0cc176f1acbf'
s=D.read_text(encoding='utf-8');e=E.read_text(encoding='utf-8');accepted=json.loads((B/'review/efa303-accepted.json').read_text());P=Path(accepted['package'])

def table(path):
 d={}
 for line in path.read_text().splitlines():
  if not line or line.startswith('#'):continue
  q,b,w,di,t=line.split();d[int(q),int(b)]=(w=='1',di=='R',int(t))
 return d

def parse_tree(block):
 lines=[x.strip()for x in block.splitlines()if x.strip()];bounds=[]
 def go(i):
  line=lines[i]
  m=re.fullmatch(r'if q ([<=]) (\d+) then',line)
  if m:
   kind,value=m[1],int(m[2]);bounds.append(value);a,i=go(i+1)
   if lines[i]=='else none':b=None;i+=1
   else:assert lines[i]=='else',lines[i];b,i=go(i+1)
   return(kind,value,a,b),i
  m=re.fullmatch(r'if read then some \((true|false), (true|false), (\d+)\) else some \((true|false), (true|false), (\d+)\)',line)
  if m:return('row',(m[1]=='true',m[2]=='true',int(m[3])),(m[4]=='true',m[5]=='true',int(m[6]))),i+1
  assert line=='none',line
  return None,i+1
 tree,end=go(0);assert end==len(lines)
 def eval_node(n,q,b):
  if n is None:return None
  if n[0]=='row':return n[1]if b else n[2]
  cond=q<n[1]if n[0]=='<'else q==n[1]
  return eval_node(n[2]if cond else n[3],q,b)
 return tree,eval_node,max(bounds)
blocks=s.split('def machine : TMN := fun q read =>')[1:];assert len(blocks)==2
results=[]
for label,block,path in [('dense',blocks[0],P/'machine.tm'),('native',blocks[1],P/'machine.native.tm')]:
 block=block.split('\ndef blank : Conf :=')[0].strip();tr,ev,hi=parse_tree(block);T=table(path)
 assert sha(path)==accepted[label+'_sha256']
 for q in range(hi+2):
  for b in [0,1]:assert ev(tr,q,b)==T.get((q,b)),(label,q,b)
 assert ev(tr,hi+1,0)is None and ev(tr,hi+1,1)is None
 results.append({'name':label,'exact_defined_rows':len(T),'all_controls_through':hi+1,'unbounded_tail_none':True})
label_text=s.split('def label (q : Fin 304) : Nat :=')[1].split('end Native')[0]
labels={int(a):int(b)for a,b in re.findall(r'\| (\d+) => (\d+)',label_text)}
assert set(labels)==set(range(303)) and '| _ => 254'in label_text;labels[303]=254
assert len(set(labels.values()))==304 and labels[0]==74
DT,NT=table(P/'machine.tm'),table(P/'machine.native.tm')
for(q,b),(w,d,t)in DT.items():assert NT[labels[q],b]==(w,d,labels[t])
# Parse the actual Lean S-expressions independently of its generator.
calc=s.split('def axioms (a b c : Nat) : List Nat :=')[1].split('inductive Derivation')[0]
tokens=re.findall(r'\(|\)|[A-Za-z][A-Za-z0-9_]*|\d+',calc);pos=0;ops={'eqCode':'E','comp':'C','pairCode':'P','sumCode':'BR','imp':'I'}
def expression():
 global pos
 token=tokens[pos];pos+=1
 if token!='(':assert token.isdigit()or token in'abc';return token
 op=tokens[pos];pos+=1;a=expression();b=expression();assert tokens[pos]==')';pos+=1
 return[ops[op],a,b]
actual=[]
while pos<len(tokens):actual.append(expression())
adapter=B/'lanes/efa-runtime/efa-next/identity25-adapters.json';axes=json.loads(adapter.read_text())['new_schemas'];order=accepted.get('retained_old_schemas',[10,0,1,2,3,4,6,7,8,9,11,12,13,14,15,16,17,18,19])
assert actual==[axes[i]for i in order]
assert '| bridge : Derivation (imp (eqCode 0 (comp 1 0)) 1)'in s
assert 'M6.Zip.Halts machine blank ↔ Nonempty (Calculus.Derivation 1)'in e
assert 'M6.Zip.Halts machine blank ↔ Nonempty (EFA1.Derivation EFA1.Formula.falsum)'in e
assert '(¬ M6.Zip.Halts machine blank) ↔ ¬ Nonempty (EFA1.Derivation EFA1.Formula.falsum)'in e
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PASS_PRE_APPROVAL_SOURCE_REVIEW_NOT_PROOF_CLOSURE','reviewer':'/root/pra_optimizer','inputs':{str(x):sha(x)for x in[D,E,B/'review/efa303-accepted.json',adapter,B/'lanes/efa-machine/efa_search.py',B/'lanes/efa-machine/theory-efa1.json']},'mechanical':{'tables':results,'relabeling_controls':304,'label_injective':True,'dense_start':0,'dense_halt':303,'exact_numeric_axioms':len(actual),'bridge_exact':True,'endpoint_polarities_exact':True},'source_review':{'standard_reference':'https://www.andrew.cmu.edu/user/avigad/Papers/elementary.pdf, printed page260','arithmetic_axioms':'All nine exact reference axioms; binary exponentiation, not only powers of two.','bounded_induction':'Literal bounded grammar; term bound omits quantified variable; arbitrary other free variables retained.','substitution':'Partial free-for substitution matches source and rejects variable capture; unchanged when variable is bound or absent.','classical_rules':'K,S,DNE plus MP, generalization, universal instantiation/distribution, reflexivity and Leibniz substitution.','universal_closures':'Arithmetic axioms are open source instances; unrestricted theorem generalization supplies their universal closures.','no_assumption_smuggling':True},'binder_counts':{'SOURCE':0,'STANDING':0,'TYPING':0,'RULED':0,'EXCESS':0},'definition_verdict':'PASS','theorem_statement_fidelity':'PASS_PRE_APPROVAL','proof_status':'UNPROVED_NOT_FROZEN','limitations':['Independent source review, not Lean endpoint closure.','Complete declaration elaboration and axiom audit against M6 imports remains root responsibility.','The conventional raw-calculus/EFA1 comparison must still be proved; no consistency theorem is assumed by these declarations.']}
(H/'efa-definition-review.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({'status':r['status'],'tables':results,'axioms':len(actual),'excess_binders':0}))
