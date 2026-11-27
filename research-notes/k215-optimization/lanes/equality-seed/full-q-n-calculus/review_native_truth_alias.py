"""Independent replay of the truth-alias extension.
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
PIN='f230da7f8192c70e1829a241ae62ac9b2da7b30e3c27f0480d22ef72361f056e'
BASEPIN='509e09105eb4d4c7a7b5e36ce1482efcdd1643f34056199ab52868addf199891'
SOURCEPIN='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
def loadpin(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
C=loadpin(THEORY/'native-truth-alias-certificate.json',PIN)
B=loadpin(THEORY/'native-recursive-glue-certificate.json',BASEPIN)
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
ns={'lru_cache':lru_cache,'Counter':Counter}
exec(compile(ast.fix_missing_locations(ast.Module(body=defs+[core],type_ignores=[])),str(reader),'exec'),ns)
replay_rows=ns['replay_rows']
expected_gate=ns['expected_gate']
audit=json.loads((THEORY/'q219-logical-delta-audit.json').read_text())['packages']['219']
assert audit['source_sha256']==SOURCEPIN and audit['parsed_exact_expected_forms'] and audit['canonical_word_and_cfg_equal']
assert audit['expected_forms'][1]==expected_gate('a','b','c')

def check(cert):
 assert cert['format']=='finite-native-truth-alias-v1'
 assert cert['parent_certificate_sha256']==BASEPIN and cert['source_pin']==SOURCEPIN
 assert cert['terms'][:len(B['terms'])]==B['terms']
 assert cert['templates'][:len(B['templates'])]==B['templates']
 assert len(cert['templates'])==89 and cert['roots']==['truthAliasVacuity']
 proved,sizes,depths,counts=replay_rows(cert)
 pool={tuple(t):i for i,t in enumerate(cert['terms'])}
 zero=pool[('NUM',0)]
 def con(k,a,b):return pool[(k,a,b)]
 U=con('I',zero,zero)
 assert U!=zero
 s=proved['truthAliasVacuity'];z,=s['parameters']
 assert s['guards']==[] and s['disequalities']==[]
 assert s['output']==con('I',U,con('Q',z,U))
 assert [r['rule'] for r in s['proof']]==['CALL','CALL','CALL','MP','GEN','MP']
 assert s['proof'][3]['formula']==U and s['proof'][4]['args']==[z,3]
 closure=set()
 def visit(name):
  if name in closure:return
  closure.add(name)
  for row in proved[name]['proof']:
   if row['rule']=='CALL':visit(row['args'][0])
 visit(s['name'])
 rules={r['rule'] for n in closure for r in proved[n]['proof'] if r['rule']!='CALL'}
 assert rules=={'GEN','R8','MP'}
 # Arithmetic identity is separate from symbolic proof replay.
 pair00=(0+0)*(0+0+1)//2+0
 numericU=4*pair00
 assert pair00==0 and numericU==0
 return {'templates':len(proved),'term_nodes':len(cert['terms']),'reachable_templates':len(closure),'reachable_rules':sorted(rules),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'symbolic_U_distinct_from_NUM0':U!=zero,'numeric_U':numericU,'all_row_counts':dict(counts)}

result=check(C)
negative=[]
for mode in ('conversion_rule','self_gen','wrong_gen_input','collapsed_symbolic_endpoint','extra_guard','future_call'):
 d=copy.deepcopy(C);s=d['templates'][-1]
 if mode=='conversion_rule':s['proof'][3]['rule']='CONVERT'
 elif mode=='self_gen':s['proof'][4]['args'][1]=4
 elif mode=='wrong_gen_input':s['proof'][4]['args'][1]=0
 elif mode=='collapsed_symbolic_endpoint':s['output']=next(i for i,t in enumerate(d['terms']) if t==['NUM',0])
 elif mode=='extra_guard':s['guards']=[[s['parameters'][0],s['parameters'][0]]]
 else:s['proof'][0]['args'][0]=s['name']
 try:check(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('Corrupted certificate accepted',mode))
result.update(status='INDEPENDENT_NATIVE_TRUTH_ALIAS_PASS',utc=datetime.now(timezone.utc).isoformat(),certificate_sha256=PIN,parent_sha256=BASEPIN,source_sha256=SOURCEPIN,negative_controls=negative,reader_sha256=hashlib.sha256(reader.read_bytes()).hexdigest(),scope='Finite symbolic native proof replay plus exact arithmetic I(0,0)=0. No silent symbolic conversion, full encoder or kernel theorem.')
(HERE/'native-truth-alias-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
