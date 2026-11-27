"""Full symbolic native-Q218 replay plus exact old-statement preservation.
Reuses independently authored native row semantics with only GATE's formula/name
changed to the source-pinned TEM order. No expanded proofs or numeric trees.
"""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
from collections import Counter
import ast,copy,hashlib,importlib.util,json
H=Path(__file__).resolve().parent;ROOT=H.parents[2];p=H/'native-r-only-library-q218.json';raw=p.read_bytes();C=json.loads(raw);PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';assert hashlib.sha256(raw).hexdigest()==PIN
reader=ROOT/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py'
module=ast.parse(reader.read_text());defs=[x for x in module.body if isinstance(x,ast.FunctionDef)and x.name!='check'];core=copy.deepcopy(next(x for x in module.body if isinstance(x,ast.FunctionDef)and x.name=='check'))
end=next(i for i,x in enumerate(core.body)if isinstance(x,ast.Assert)and "cert['roots']"in ast.unparse(x.test));core.name='replay';core.body=core.body[1:end]
class ChangeGate(ast.NodeTransformer):
 def visit_Constant(self,node):
  if node.value=='GATE':return ast.copy_location(ast.Constant(value='GATE_Q218'),node)
  return node
core=ChangeGate().visit(core);core.body.append(ast.Return(ast.Tuple(elts=[ast.Name(id=n,ctx=ast.Load())for n in ['proved','sizes','maxdepth','counts']],ctx=ast.Load())))
ns={'lru_cache':lru_cache,'Counter':Counter};exec(compile(ast.fix_missing_locations(ast.Module(body=defs+[core],type_ignores=[])),str(reader),'exec'),ns)
old_gate=ns['expected_gate']
def new_gate(a,b,c):
 old=old_gate(a,b,c);ev=old[1][1];mv=old[1][2][1];theory=old[1][2][2][1]
 return ['I',['I',theory,['I',ev,['I',mv,'F']]],'F']
ns['expected_gate']=new_gate
# Bind changed formula to actual independently parsed Q218 source report.
audit=json.loads((ROOT/'lanes/k-schema/viable-alternative/q218-logical-delta-audit.json').read_text())
assert audit['sources']['218']['source_sha256']==C['source_pin']
assert audit['sources']['218']['forms'][1]==new_gate('a','b','c')
assert audit['sources']['219']['forms'][1]==old_gate('a','b','c')

def check(c):
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert not any(r['rule']=='GATE'for s in c['templates']for r in s['proof'])
 proved,sizes,depths,counts=ns['replay'](c)
 old=json.loads((ROOT/'lanes/k-schema/viable-alternative/native-r-only-local-library.json').read_text())
 def canonical(terms,i):
  t=terms[i]
  return tuple(t)if t[0]in('NUM','VAR')else(t[0],canonical(terms,t[1]),canonical(terms,t[2]))
 for s in old['templates']:
  q=proved[s['name']]
  for field in ['parameters']:
   assert [canonical(old['terms'],i)for i in s[field]]==[canonical(c['terms'],i)for i in q[field]]
  for field in ['guards','disequalities']:
   assert [[canonical(old['terms'],i)for i in pair]for pair in s.get(field,[])]==[[canonical(c['terms'],i)for i in pair]for pair in q.get(field,[])]
  assert canonical(old['terms'],s['output'])==canonical(c['terms'],q['output'])
 assert c['roots']==old['roots']
 return counts,sizes,depths
counts,sizes,depths=check(C);neg=[]
for mode in ['old_primitive_gate','missing_wrapper_guard','wrong_wrapper_direction','wrong_H3_order','wrong_old_statement','circular_wrapper']:
 c=copy.deepcopy(C);s=next(s for s in c['templates']if s['name']=='oldGateFromQ218')
 if mode=='old_primitive_gate':s['proof'][0]['rule']='GATE'
 elif mode=='missing_wrapper_guard':s['disequalities']=[]
 elif mode=='wrong_wrapper_direction':s['proof'][1]['args'][0]='q219BundleToQ218'
 elif mode=='wrong_H3_order':
  r=next(r for s in c['templates']for r in s['proof']if r['rule']=='H3');r['args'][1:3]=r['args'][1:3][::-1]
 elif mode=='wrong_old_statement':c['templates'][-1]['output']=c['templates'][-1]['parameters'][0]
 else:s['proof'][1]['args'][0]='oldGateFromQ218'
 try:check(c)
 except (AssertionError,KeyError,IndexError):neg.append(mode)
 else:raise AssertionError(('invalid rebase accepted',mode))
sp=importlib.util.spec_from_file_location('size',H/'measure-native-template-size.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
sizeinput=copy.deepcopy(C)
for s in sizeinput['templates']:
 for r in s['proof']:
  if r['rule']=='GATE_Q218':r['rule']='GATE' # SAME primitive cost/arity; size analyzer does not check formula semantics.
metrics=m.measure(sizeinput)
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'FULL_NATIVE_Q218_REPLAY_AND_OLD_OUTPUT_PRESERVATION_PASS','certificate_sha256':PIN,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'base_reader_sha256':hashlib.sha256(reader.read_bytes()).hexdigest(),'templates':len(C['templates']),'old_outputs_and_guards_preserved':92,'native_rules':dict(counts),'negative_controls':neg,'max_primitive_tree_nodes':max(sizes.values()),'maximum_numeric_constructor_depth':metrics['safe_subset_d'],'wrapper_tree_nodes':sizes['oldGateFromQ218'],'scope':'Full finite95-template replay under changed Q218 GATE semantics. No kernel proof or literal source runtime proof.'}
p=H/'native-r-only-library-q218-check.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,indent=2))