"""Independent replay of the existential-elimination extension.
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
PIN='fa7a109b1575b77937553d2f3a84a6f1dcf6ead49aa3792b1da075d6afe04468'
BASEPIN='2dce84e291e0de10d8d72ac75fa7b7bc4bd9fa18d13539deb6d9c3c497484b47'
SOURCEPIN='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
def loadpin(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
C=loadpin(THEORY/'native-exists-elim-certificate.json',PIN)
B=loadpin(THEORY/'native-structural-vacuity-certificate.json',BASEPIN)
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
 assert cert['format']=='finite-native-exists-elim-v1'
 assert cert['parent_certificate_sha256']==BASEPIN and cert['source_pin']==SOURCEPIN
 assert cert['terms'][:len(B['terms'])]==B['terms']
 assert cert['templates'][:len(B['templates'])]==B['templates']
 assert len(cert['templates'])==76 and cert['roots']==['existsElimQuantifiedVacuity']
 proved,sizes,depths,counts=replay_rows(cert)
 pool={tuple(t):i for i,t in enumerate(cert['terms'])}
 def con(k,a,b):return pool[(k,a,b)]
 def I(a,b):return con('I',a,b)
 def Q(a,b):return con('Q',a,b)
 one=pool[('NUM',1)]
 def N(a):return I(a,one)
 s=proved[cert['roots'][0]];x,a,b=s['parameters']
 assert s['output']==I(Q(x,I(b,Q(x,b))),I(Q(x,I(a,b)),I(N(Q(x,N(a))),b)))
 assert s['guards']==[] and s['disequalities']==[]
 assert all(r['rule'] in ('CALL','MP','GEN','H1','H6') for r in s['proof'])
 gs=[s['proof'][r['args'][1]]['formula'] for r in s['proof'] if r['rule']=='GEN']
 assert gs==[I(I(a,b),I(N(b),N(a)))]
 closure=set()
 def visit(name):
  if name in closure:return
  closure.add(name)
  for row in proved[name]['proof']:
   if row['rule']=='CALL':visit(row['args'][0])
 visit(s['name'])
 rules={r['rule'] for n in closure for r in proved[n]['proof'] if r['rule']!='CALL'}
 assert rules=={'GEN','R8','H1','H6','MP'}
 return {'templates':len(proved),'term_nodes':len(cert['terms']),'reachable_templates':len(closure),'reachable_rules':sorted(rules),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'all_row_counts':dict(counts),'new_gen_sites':1}

result=check(C)
negative=[]
for mode in ('self_gen','wrong_gen_label','hypothesis_rule','future_call','reversed_mp','extra_guard','wrong_endpoint'):
 d=copy.deepcopy(C);s=d['templates'][-1]
 if mode=='self_gen':
  i,r=next((i,r) for i,r in enumerate(s['proof']) if r['rule']=='GEN');r['args'][1]=i
 elif mode=='wrong_gen_label':
  r=next(r for r in s['proof'] if r['rule']=='GEN');r['args'][0]=s['parameters'][1]
 elif mode=='hypothesis_rule':s['proof'][0]['rule']='HYP'
 elif mode=='future_call':
  r=next(r for r in s['proof'] if r['rule']=='CALL');r['args'][0]=s['name']
 elif mode=='reversed_mp':
  r=next(r for r in s['proof'] if r['rule']=='MP');r['args'].reverse()
 elif mode=='extra_guard':s['disequalities']=[s['parameters'][:2]]
 else:s['output']=s['parameters'][0]
 try:check(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('Corrupted certificate accepted',mode))
result.update(status='INDEPENDENT_NATIVE_EXISTS_ELIM_PASS',utc=datetime.now(timezone.utc).isoformat(),certificate_sha256=PIN,parent_sha256=BASEPIN,source_sha256=SOURCEPIN,negative_controls=negative,reader_sha256=hashlib.sha256(reader.read_bytes()).hexdigest(),scope='Finite native proof-DAG replay with explicit quantified target vacuity. No flat proof expansion, kernel proof or complete compiler.')
(HERE/'native-exists-elim-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
