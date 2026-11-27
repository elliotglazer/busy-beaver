"""Independent replay of the R-atom-transport extension.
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
PIN='90011232fdfe4d88b0d0c7fa76abc05cd0374e1eb05e193a1b9e7546acbd3771'
BASEPIN='fa7a109b1575b77937553d2f3a84a6f1dcf6ead49aa3792b1da075d6afe04468'
SOURCEPIN='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
def loadpin(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
C=loadpin(THEORY/'native-r-atom-transport-certificate.json',PIN)
B=loadpin(THEORY/'native-exists-elim-certificate.json',BASEPIN)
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
 assert cert['format']=='finite-native-r-atom-transport-v1'
 assert cert['parent_certificate_sha256']==BASEPIN and cert['source_pin']==SOURCEPIN
 assert cert['terms'][:len(B['terms'])]==B['terms']
 assert cert['templates'][:len(B['templates'])]==B['templates']
 expected=['rAtomFirstForward','rAtomFirstReverse','rAtomSecondForward','rAtomSecondReverse','rAtomDiagonalForward','rAtomDiagonalReverse','primitiveMembershipVacuity']
 assert len(cert['templates'])==83 and cert['roots']==expected
 proved,sizes,depths,counts=replay_rows(cert)
 pool={tuple(t):i for i,t in enumerate(cert['terms'])}
 def con(k,a,b):return pool[(k,a,b)]
 def I(a,b):return con('I',a,b)
 def Q(a,b):return con('Q',a,b)
 def R(a,b):return con('R',a,b)
 def E(a,b):return con('E',a,b)
 for name in expected[:6]:
  s=proved[name];assert s['guards']==[] and s['disequalities']==[]
  assert all(r['rule'] in ('CALL','MP','H3','H4','SYM') for r in s['proof'])
  if 'Diagonal' in name:
   x,y=s['parameters'];a0,b0=R(x,x),R(y,y)
  else:
   x,y,a=s['parameters']
   a0,b0=(R(x,a),R(y,a)) if 'First' in name else (R(a,x),R(a,y))
  if name.endswith('Reverse'):a0,b0=b0,a0
  assert s['output']==I(E(y,x),I(a0,b0))
 s=proved['primitiveMembershipVacuity'];x,y,z=s['parameters']
 assert s['guards']==[] and s['disequalities']==[[z,x],[z,y]]
 assert s['output']==I(R(x,y),Q(z,R(x,y)))
 assert all(r['rule'] in ('CALL','MP','GATE','H1') for r in s['proof'])
 reach={}
 for root in expected:
  closure=set()
  def visit(name):
   if name in closure:return
   closure.add(name)
   for row in proved[name]['proof']:
    if row['rule']=='CALL':visit(row['args'][0])
  visit(root)
  rules={r['rule'] for n in closure for r in proved[n]['proof'] if r['rule']!='CALL'}
  assert 'GEN' not in rules and 'SUBST' not in rules and 'HYP' not in rules
  reach[root]={'templates':len(closure),'rules':sorted(rules),'tree_nodes':sizes[root],'tree_depth':depths[root]}
 return {'templates':len(proved),'term_nodes':len(cert['terms']),'roots':reach,'all_row_counts':dict(counts)}

result=check(C)
negative=[]
for mode in ('missing_vacuity_guard','extra_transport_guard','wrong_h3','wrong_h4','wrong_sym','substitution_rule','reversed_mp','future_call'):
 d=copy.deepcopy(C);s=d['templates'][-7]
 if mode=='missing_vacuity_guard':d['templates'][-1]['disequalities'].pop()
 elif mode=='extra_transport_guard':s['disequalities']=[s['parameters'][:2]]
 elif mode in ('wrong_h3','wrong_h4','wrong_sym'):
  rule={'wrong_h3':'H3','wrong_h4':'H4','wrong_sym':'SYM'}[mode]
  s=next(t for t in d['templates'][76:] if any(r['rule']==rule for r in t['proof']))
  r=next(r for r in s['proof'] if r['rule']==rule);r['args'][0],r['args'][1]=r['args'][1],r['args'][0]
 elif mode=='substitution_rule':s['proof'][0]['rule']='SUBST'
 elif mode=='reversed_mp':
  r=next(r for r in s['proof'] if r['rule']=='MP');r['args'].reverse()
 else:
  r=next(r for r in s['proof'] if r['rule']=='CALL');r['args'][0]=s['name']
 try:check(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('Corrupted certificate accepted',mode))
result.update(status='INDEPENDENT_NATIVE_R_ATOM_TRANSPORT_PASS',utc=datetime.now(timezone.utc).isoformat(),certificate_sha256=PIN,parent_sha256=BASEPIN,source_sha256=SOURCEPIN,negative_controls=negative,reader_sha256=hashlib.sha256(reader.read_bytes()).hexdigest(),scope='Finite native proof-DAG replay. Universal natural-valued parameters include repeated/zero labels; no flat numeric proof expansion, kernel theorem or raw E substitution.')
(HERE/'native-r-atom-transport-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
