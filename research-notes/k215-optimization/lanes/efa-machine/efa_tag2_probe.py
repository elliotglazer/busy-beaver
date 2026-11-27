"""One exact EFA308 formula-tag probe; no allocation or source replacement."""
from pathlib import Path
import hashlib,importlib.util,itertools,json,sys
from math import isqrt
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;OUT=H/'tag2-probe'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'))
import baseline as e
spec=importlib.util.spec_from_file_location('efa308_tag2_builder',L/'efa-runtime/efa_pa_driver.py')
b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
SOURCE=L/'efa-runtime/efa308-native-pa/source.sites.json'
PIN='4ba97fe587cc2e52759f8763a62d4fa7b5b6433758e1c230d72c04a2bf11566b'
SCHEMA='9382ec822c32c5d447a709c19b94a8de19710e19d70fabc7d3b10e32f4836917'
assert sha(SOURCE)==PIN and sha(H/'efa-sum-formulas.json')==SCHEMA
tree=e.s.tree(json.loads(SOURCE.read_text()));oldword=e.flat(tree)
order=[10]+list(range(10))+list(range(11,20))+[20]
oldtokens=[t for j in order for t in b.tokens(b.axioms[j])]
edits={};removed=[];cursor=99;replacement=[];token_spans=[]
for token in oldtokens:
 oldmacro=e.flat(b.mac[token]);end=cursor+len(oldmacro)
 assert oldword[cursor:end]==oldmacro,(token,cursor,end)
 token_spans.append([token,cursor,end])
 if token=='E':
  newmacro=e.flat(b.mac['BR'])
  assert oldmacro==newmacro+(('CI',1),)
  edits[cursor,end]=b.mac['BR'];removed.append(end-1)
 else:newmacro=oldmacro
 replacement.extend(newmacro);cursor=end
assert cursor==6945 and len(oldword)==7099
answer=e.sp.apply_closed_splices(tree,edits)
newrows=e.s.sites(answer);newword=e.flat(answer)
assert newword==oldword[:99]+tuple(replacement)+oldword[cursor:]
oldgraph=e.s.graph_intervals(e.s.sites(tree));newgraph=e.s.graph_intervals(newrows)
assert newgraph==e.s.graph_arithmetic(newrows)[0]
deleted=set(removed);kept=[i for i in range(len(oldword)) if i not in deleted]
old_to_new={i:j for j,i in enumerate(kept)}
assert len(kept)==len(newword)
def redirect(i):
 seen=set()
 while i in deleted:
  assert i not in seen;seen.add(i)
  effect,targets=oldgraph[i]
  assert effect==['increment',1] and len(targets)==1
  i=targets[0]
 return old_to_new[i]
for j,i in enumerate(kept):
 effect,targets=oldgraph[i]
 assert newgraph[j]==[effect,[redirect(t) for t in targets]],(i,j)

def enc(ast,env,tag):
 if isinstance(ast,str):return int(ast) if ast.isdigit() else env[ast]
 op,a,c=ast;v,w=enc(a,env,tag),enc(c,env,tag);p=(v+w)*(v+w+1)//2+w
 return {'C':4*p,'P':4*p+3,'BR':4*p+2,'I':4*p,'E':4*p+tag}[op]
def unpair(n):
 k=(isqrt(8*n+1)-1)//2;v=n-k*(k+1)//2
 return k-v,v
def pair(a,b):return (a+b)*(a+b+1)//2+b
def tau(n):
 if n in (0,1,2):return n
 if n%4==3:return n-1
 assert n%4==0
 a,c=unpair(n//4)
 return 4*pair(tau(a),tau(c))
def sigma(n):
 if n in (0,1):return n
 if n%4==2:return n+1
 assert n%4==0
 a,c=unpair(n//4)
 return 4*pair(sigma(a),sigma(c))
checks=0
for av,bv,cv in itertools.product(range(3),repeat=3):
 env={'a':av,'b':bv,'c':cv}
 for ax in b.axioms:
  old,new=enc(ax,env,3),enc(ax,env,2)
  assert old>=2 and new>=2 and tau(old)==new and sigma(new)==old
  checks+=1
target=enc(b.F,{},2);bridge=enc(b.bridge,{},2)
assert target==58 and bridge==7084
assert enc(b.axioms[2],{'a':0,'b':0,'c':0},2)==2
OUT.mkdir(exist_ok=True)
raw=e.s.compact(newrows);path=OUT/'efa308-tag2.sites.json';path.write_bytes(raw)
report={'status':'PASS_EXACT_FORMULA_TAG2_SOURCE_PROBE','source':str(path),
 'source_sha256':hashlib.sha256(raw).hexdigest(),'parent_source':str(SOURCE),
 'parent_source_sha256':PIN,'frozen20_schema_sha256':SCHEMA,
 'before':e.s.metrics(tree),'after':e.s.metrics(answer),
 'equation_tokens_retagged':len(edits),'deleted_increment_ordinals':removed,
 'emission_order':order,'old_emitter_span':[99,cursor],
 'new_emitter_span':[99,cursor-len(edits)],'stack_heads':21,
 'target_equality':target,'bridge':bridge,'machine_goal':1,
 'dummy2':'E2(0,0), exactly row2 at a=0',
 'numeric_schema_instances':checks,'whole_word_checked':True,
 'whole_CFG_exact_increment_contraction_checked':True,
 'outside_emitter_preserved':True,'term_tags_unchanged':True,
 'allocated':False,'runtime_checked':False,'kernel_checked':False}
(OUT/'probe.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
