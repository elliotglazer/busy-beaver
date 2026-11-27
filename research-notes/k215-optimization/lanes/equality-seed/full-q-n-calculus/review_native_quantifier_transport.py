"""Independent replay of the bounded quantifier-transport extension.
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
PIN='5f6317e685a775b0dc935c7a979d7634ec7ebc9df7eb14e17fc65c246a0476e7'
BASEPIN='4d720468e6c6ad621c5d76e4980578a7229db5358d78693479c610da19caa0d5'
SOURCEPIN='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
def loadpin(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
C=loadpin(THEORY/'native-quantifier-transport-certificate.json',PIN)
B=loadpin(THEORY/'native-implication-transport-certificate.json',BASEPIN)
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
 assert cert['format']=='finite-native-quantifier-transport-v1'
 assert cert['parent_certificate_sha256']==BASEPIN and cert['source_pin']==SOURCEPIN
 assert cert['terms'][:len(B['terms'])]==B['terms']
 assert cert['templates'][:len(B['templates'])]==B['templates']
 assert len(cert['templates'])==73
 assert cert['roots']==['conditionalForallLift','primitiveEqualityForallLift']
 proved,sizes,depths,counts=replay_rows(cert)
 pool={tuple(t):i for i,t in enumerate(cert['terms'])}
 def con(k,a,b):return pool[(k,a,b)]
 def I(a,b):return con('I',a,b)
 def Q(a,b):return con('Q',a,b)
 def E(a,b):return con('E',a,b)
 def chain(*a):
  r=a[-1]
  for x in reversed(a[:-1]):r=I(x,r)
  return r
 generic=proved['conditionalForallLift'];h,z,a,b=generic['parameters']
 assert generic['guards']==[] and generic['disequalities']==[]
 assert generic['output']==chain(I(h,Q(z,h)),Q(z,chain(h,a,b)),h,Q(z,a),Q(z,b))
 supplier=proved['primitiveEqualityVacuity'];x,y,z=supplier['parameters']
 assert supplier['guards']==[] and supplier['disequalities']==[[z,x],[z,y]]
 assert supplier['output']==I(E(y,x),Q(z,E(y,x)))
 special=proved['primitiveEqualityForallLift'];x,y,z,a,b=special['parameters']
 assert special['guards']==[] and special['disequalities']==[[z,x],[z,y]]
 assert special['output']==chain(Q(z,chain(E(y,x),a,b)),E(y,x),Q(z,a),Q(z,b))
 for s in (generic,supplier,special):
  assert all(r['rule'] in ('CALL','MP','GATE','H1','H6') for r in s['proof'])
 assert all(r['rule'] in ('CALL','MP','H6') for r in generic['proof'])
 assert all(r['rule'] in ('CALL','MP') for r in special['proof'])
 reach={}
 for root in cert['roots']:
  closure=set()
  def visit(name):
   if name in closure:return
   closure.add(name)
   for row in proved[name]['proof']:
    if row['rule']=='CALL':visit(row['args'][0])
  visit(root)
  rules={r['rule'] for n in closure for r in proved[n]['proof'] if r['rule']!='CALL'}
  assert 'GEN' not in rules and 'HYP' not in rules and 'SUBST' not in rules
  reach[root]={'templates':len(closure),'rules':sorted(rules),'tree_nodes':sizes[root],'tree_depth':depths[root]}
 assert set(reach['conditionalForallLift']['rules'])=={'H6','MP','R8'}
 return {'templates':len(proved),'term_nodes':len(cert['terms']),'roots':reach,'all_row_counts':dict(counts)}

result=check(C)
negative=[]
for mode in ('missing_gate_guard','reversed_gate','open_gen','future_call','reversed_mp','extra_root_guard','wrong_endpoint'):
 d=copy.deepcopy(C)
 generic=next(s for s in d['templates'] if s['name']=='conditionalForallLift')
 supplier=next(s for s in d['templates'] if s['name']=='primitiveEqualityVacuity')
 special=next(s for s in d['templates'] if s['name']=='primitiveEqualityForallLift')
 if mode=='missing_gate_guard':supplier['disequalities'].pop()
 elif mode=='reversed_gate':
  r=next(r for r in supplier['proof'] if r['rule']=='GATE');r['args'][:2]=reversed(r['args'][:2])
 elif mode=='open_gen':generic['proof'][0]['rule']='HYP'
 elif mode=='future_call':
  r=next(r for r in generic['proof'] if r['rule']=='CALL');r['args'][0]='conditionalForallLift'
 elif mode=='reversed_mp':
  r=next(r for r in generic['proof'] if r['rule']=='MP');r['args'].reverse()
 elif mode=='extra_root_guard':generic['disequalities']=[generic['parameters'][:2]]
 else:special['output']=special['parameters'][0]
 try:check(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('Corrupted certificate accepted',mode))
result.update(status='INDEPENDENT_NATIVE_QUANTIFIER_TRANSPORT_PASS',utc=datetime.now(timezone.utc).isoformat(),certificate_sha256=PIN,parent_sha256=BASEPIN,source_sha256=SOURCEPIN,negative_controls=negative,reader_sha256=hashlib.sha256(reader.read_bytes()).hexdigest(),scope='Finite native proof-DAG replay. No expanded proof files, kernel proof, complete recursive alpha compiler, or runtime claim.')
(HERE/'native-quantifier-transport-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
