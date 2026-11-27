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
PIN='0702eaa90e9e61960639191f69a32ca2dc3a2ddd9694c14755fd35b697242257'
BASEPIN='e398e92f09116b6b99b437c531b55e8da7d73e03069a02a4182c89648f878fb4'
SOURCEPIN='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
def loadpin(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
C=loadpin(THEORY/'native-positive-recursive-cases.json',PIN)
B=loadpin(THEORY/'native-positive-recursive-example.json',BASEPIN)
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

# These expected trees are authored independently of the producer receipt.
CASES=[
 ('implicationDiagonal', ('I',('R',1,1),('Q',1,('R',1,2))),1,3,
  ('I',('R',3,3),('Q',1,('R',1,2)))),
 ('protectedFalsity', ('I',('F',),('Q',2,('R',2,1))),1,3,
  ('I',('F',),('Q',2,('R',2,3)))),
 ('sameVariable', ('R',1,2),1,1,('R',1,2))]

def check(cert):
 assert cert['format']=='finite-native-positive-recursive-cases-v1'
 assert cert['parent_certificate_sha256']==BASEPIN and cert['source_pin']==SOURCEPIN
 assert cert['terms'][:len(B['terms'])]==B['terms']
 assert cert['templates'][:len(B['templates'])]==B['templates']
 roots=[name+d for name,*_ in CASES for d in ('Forward','Reverse')]
 assert len(cert['templates'])==100 and cert['roots']==roots
 proved,sizes,depths,counts=replay_rows(cert)
 pool={tuple(t):i for i,t in enumerate(cert['terms'])}
 def node(k,a,b):return pool[(k,a,b)]
 def num(n):return pool[('NUM',n)]
 def symbolic(t):
  if t[0]=='F':return num(1)
  if t[0]=='R':return node('R',num(t[1]),num(t[2]))
  if t[0]=='I':return node('I',symbolic(t[1]),symbolic(t[2]))
  assert t[0]=='Q';return node('Q',num(t[1]),symbolic(t[2]))
 def pair(a,b):return (a+b)*(a+b+1)//2+b
 def i(a,b):return 4*pair(a,b)
 def q(x,a):return 4*pair(a,x)+2
 def numerical(t):
  if t[0]=='F':return 1
  if t[0]=='R':return i(t[1],t[2])+1
  if t[0]=='I':return i(numerical(t[1]),numerical(t[2]))
  assert t[0]=='Q';return q(t[1],numerical(t[2]))
 @lru_cache(None)
 def value(n):
  t=cert['terms'][n]
  if t[0]=='NUM':return t[1]
  assert t[0]!='VAR'
  a,b=value(t[1]),value(t[2]);assert max(a.bit_length(),b.bit_length())<=512
  v=q(a,b) if t[0]=='Q' else i(a,b)+{'I':0,'R':1,'E':3}[t[0]]
  assert v.bit_length()<=512
  return v
 outputs={};formula_codes={}
 for name,source,x,y,target in CASES:
  left=node('Q',num(x),symbolic(source));right=node('Q',num(y),symbolic(target))
  lv=q(x,numerical(source));rv=q(y,numerical(target))
  assert value(left)==lv and value(right)==rv
  formula_codes[name]={'source_body':numerical(source),'target_body':numerical(target),'left':lv,'right':rv}
  for suffix,a,b,na,nb in [('Forward',left,right,lv,rv),('Reverse',right,left,rv,lv)]:
   s=proved[name+suffix]
   assert s['parameters']==[] and s['guards']==[] and s['disequalities']==[]
   assert s['output']==node('I',a,b)
   assert all(r['rule'] in ('CALL','MP','GEN','SYM') for r in s['proof'])
   outputs[name+suffix]=value(s['output']);assert outputs[name+suffix]==i(na,nb)
 # F is the fixed numeral 1, not a re-decoded membership atom.
 assert symbolic(('F',))==num(1)
 assert symbolic(('R',1,1))!=num(1)
 # Guards can be discharged only for distinct literal natural labels.
 z=num(0);assert not literal_or_declared_neq(cert['terms'],z,node('I',z,z),set())
 assert literal_or_declared_neq(cert['terms'],num(1),num(3),set())
 assert not literal_or_declared_neq(cert['terms'],num(1),num(1),set())
 return {'templates':len(proved),'term_nodes':len(cert['terms']),'formula_codes':formula_codes,
 'endpoint_codes':outputs,'endpoint_bits':{k:v.bit_length() for k,v in outputs.items()},
 'tree_nodes':{n:sizes[n] for n in roots},'tree_depth':{n:depths[n] for n in roots},
 'new_gen_rows':sum(r['rule']=='GEN' for n in roots for r in proved[n]['proof']),
 'new_root_rows':{n:len(proved[n]['proof']) for n in roots},'all_row_counts':dict(counts)}

result=check(C)
negative=[]
for mode in ('wrong_diagonal_endpoint','wrong_falsity_endpoint','wrong_same_variable_endpoint','self_gen','self_call','literal_guard_collision','extra_root_assumption','substitution_rule'):
 d=copy.deepcopy(C);s=d['templates'][-6]
 if mode=='wrong_diagonal_endpoint':s['output']=d['templates'][-5]['output']
 elif mode=='wrong_falsity_endpoint':d['templates'][-4]['output']=s['output']
 elif mode=='wrong_same_variable_endpoint':d['templates'][-2]['output']=s['output']
 elif mode=='self_gen':
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='GEN');r['args'][1]=j
 elif mode=='self_call':s['proof'][0]['args'][0]=s['name']
 elif mode=='literal_guard_collision':
  r=next(r for r in s['proof'] if r['rule']=='CALL' and r['args'][0]=='primitiveMembershipVacuity')
  r['args'][1][2]=r['args'][1][0]
 elif mode=='extra_root_assumption':
  nums=[i for i,t in enumerate(d['terms']) if t in (['NUM',1],['NUM',3])];s['disequalities']=[nums]
 else:s['proof'][0]['rule']='SUBST'
 try:check(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('Invalid concrete proof accepted',mode))
result.update(status='INDEPENDENT_POSITIVE_RECURSIVE_CASES_PASS',utc=datetime.now(timezone.utc).isoformat(),
 certificate_sha256=PIN,parent_certificate_sha256=BASEPIN,source_sha256=SOURCEPIN,
 negative_controls=negative,scope='Three additional concrete recursive alpha cases and exact numeric endpoints. No all-input compiler or internal weak-arithmetic theorem.')
(HERE/'positive-recursive-cases-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
