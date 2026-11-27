"""Independent replay of the first concrete recursive example.
Reuses only the native row semantics of our accepted implication reader.
No producer code or expanded proof tree is executed.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime, timezone
import ast, copy, hashlib, json
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
THEORY=ROOT/'lanes/k-schema/viable-alternative'
PIN='e398e92f09116b6b99b437c531b55e8da7d73e03069a02a4182c89648f878fb4'
BASEPIN='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'
SOURCEPIN='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
def loadpin(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
C=loadpin(THEORY/'native-positive-recursive-example.json',PIN)
B=loadpin(THEORY/'native-r-only-local-library.json',BASEPIN)
assert hashlib.sha256((ROOT/'lanes/q-machine/viable-alternative/q-full219/source.sites.json').read_bytes()).hexdigest()==SOURCEPIN
# Extract the independently authored row reader, excluding its old root checks.
reader=HERE/'review_native_implication_transport.py'
module=ast.parse(reader.read_text())
defs=[x for x in module.body if isinstance(x,ast.FunctionDef) and x.name not in ('check',)]
core=copy.deepcopy(next(x for x in module.body if isinstance(x,ast.FunctionDef) and x.name=='check'))
end=next(i for i,x in enumerate(core.body) if isinstance(x,ast.Assert) and "cert['roots']" in ast.unparse(x.test))
assert ast.unparse(core.body[0]).startswith("assert cert['format']")
core.name='replay_rows';core.body=core.body[1:end]
core.body.append(ast.Return(ast.Tuple(elts=[ast.Name(id=n,ctx=ast.Load()) for n in ('proved','sizes','maxdepth','counts')],ctx=ast.Load())))
for node in ast.walk(core):
 if isinstance(node,ast.FunctionDef) and node.name=='neq':
  node.body=ast.parse('return literal_or_declared_neq(terms,u,v,assumptions)').body
ns={'lru_cache':lru_cache,'Counter':Counter}
exec(compile(ast.fix_missing_locations(ast.Module(body=defs+[core],type_ignores=[])),str(reader),'exec'),ns)
replay_rows=ns['replay_rows']
expected_gate=ns['expected_gate']
audit=json.loads((THEORY/'q219-logical-delta-audit.json').read_text())['packages']['219']
assert audit['source_sha256']==SOURCEPIN and audit['parsed_exact_expected_forms'] and audit['canonical_word_and_cfg_equal']
assert audit['expected_forms'][1]==expected_gate('a','b','c')

def literal_or_declared_neq(terms,u,v,assumptions):
 if u==v:return False
 if frozenset((u,v)) in assumptions:return True
 a,b=terms[u],terms[v]
 return a[0]=='NUM' and b[0]=='NUM' and a[1]!=b[1]
ns['literal_or_declared_neq']=literal_or_declared_neq

def check(cert):
 assert cert['format']=='finite-native-positive-recursive-example-v1'
 assert cert['parent_certificate_sha256']==BASEPIN and cert['source_pin']==SOURCEPIN
 assert cert['terms'][:len(B['terms'])]==B['terms']
 assert cert['templates'][:len(B['templates'])]==B['templates']
 roots=['positiveCaptureAlphaForward','positiveCaptureAlphaReverse']
 assert len(cert['templates'])==94 and cert['roots']==roots
 proved,sizes,depths,counts=replay_rows(cert)
 pool={tuple(t):i for i,t in enumerate(cert['terms'])}
 def node(k,a,b):return pool[(k,a,b)]
 def num(n):return pool[('NUM',n)]
 one,two,three=num(1),num(2),num(3)
 left=node('Q',one,node('Q',two,node('R',one,two)))
 right=node('Q',two,node('Q',three,node('R',two,three)))
 for name,a,b in zip(roots,(left,right),(right,left)):
  s=proved[name]
  assert s['parameters']==[] and s['guards']==[] and s['disequalities']==[]
  assert s['output']==node('I',a,b)
  assert all(r['rule'] in ('CALL','MP','GEN','SYM') for r in s['proof'])
 # Only literal numerical disequalities are newly discharged.
 zero=num(0);zeroI=node('I',zero,zero)
 assert literal_or_declared_neq(cert['terms'],one,two,set())
 assert not literal_or_declared_neq(cert['terms'],one,one,set())
 assert not literal_or_declared_neq(cert['terms'],zero,zeroI,set())
 assert not literal_or_declared_neq(cert['terms'],node('R',one,two),one,set())
 # Evaluate ONLY endpoint subgraphs, with an explicit small output-size cap.
 def pair(a,b):return (a+b)*(a+b+1)//2+b
 def qi(x,a):return 4*pair(a,x)+2
 def ri(a,b):return 4*pair(a,b)+1
 def ii(a,b):return 4*pair(a,b)
 @lru_cache(None)
 def value(t):
  v=cert['terms'][t]
  if v[0]=='NUM':return v[1]
  assert v[0]!='VAR'
  a,b=value(v[1]),value(v[2])
  assert max(a.bit_length(),b.bit_length())<=256
  out=qi(a,b) if v[0]=='Q' else 4*pair(a,b)+{'I':0,'R':1,'E':3}[v[0]]
  assert out.bit_length()<=256
  return out
 expected_left=qi(1,qi(2,ri(1,2)))
 expected_right=qi(2,qi(3,ri(2,3)))
 assert value(left)==expected_left and value(right)==expected_right
 values={}
 for name,a,b in zip(roots,(expected_left,expected_right),(expected_right,expected_left)):
  values[name]=value(proved[name]['output']);assert values[name]==ii(a,b)
 assert 1+max(0,1,2)==3
 return {'templates':len(proved),'term_nodes':len(cert['terms']),'left_code':expected_left,'right_code':expected_right,'endpoint_codes':values,'endpoint_bits':{k:v.bit_length() for k,v in values.items()},'tree_nodes':{n:sizes[n] for n in roots},'tree_depth':{n:depths[n] for n in roots},'new_gen_rows':sum(r['rule']=='GEN' for n in roots for r in proved[n]['proof']),'all_row_counts':dict(counts)}
result=check(C)
negative=[]
for mode in ('capture_endpoint','wrong_gen_input','self_call','literal_guard_collision','assumed_guard','substitution_rule'):
 d=copy.deepcopy(C);s=d['templates'][-2]
 if mode=='capture_endpoint':s['output']=d['templates'][-1]['output']
 elif mode=='wrong_gen_input':
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='GEN');r['args'][1]=j
 elif mode=='self_call':s['proof'][0]['args'][0]=s['name']
 elif mode=='literal_guard_collision':
  r=next(r for r in s['proof'] if r['rule']=='CALL' and r['args'][0]=='primitiveMembershipVacuity')
  r['args'][1][2]=r['args'][1][0]
 elif mode=='assumed_guard':
  nums=[i for i,t in enumerate(d['terms']) if t in (['NUM',1],['NUM',2])];s['disequalities']=[nums]
 else:s['proof'][0]['rule']='SUBST'
 try:check(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('Bad concrete proof accepted',mode))
result.update(status='INDEPENDENT_POSITIVE_RECURSIVE_EXAMPLE_PASS',utc=datetime.now(timezone.utc).isoformat(),certificate_sha256=PIN,parent_library_sha256=BASEPIN,source_sha256=SOURCEPIN,negative_controls=negative,scope='Concrete first recursive alpha proof and exact numeric endpoints only. No full all-input correctness or numeric proof-tree expansion.')
(HERE/'positive-recursive-example-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
