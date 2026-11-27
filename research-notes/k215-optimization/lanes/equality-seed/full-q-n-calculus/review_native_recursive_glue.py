"""Independent replay of the recursive-composition extension.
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
PIN='509e09105eb4d4c7a7b5e36ce1482efcdd1643f34056199ab52868addf199891'
BASEPIN='90011232fdfe4d88b0d0c7fa76abc05cd0374e1eb05e193a1b9e7546acbd3771'
SOURCEPIN='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
def loadpin(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
C=loadpin(THEORY/'native-recursive-glue-certificate.json',PIN)
B=loadpin(THEORY/'native-r-atom-transport-certificate.json',BASEPIN)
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
 assert cert['format']=='finite-native-recursive-glue-v1'
 assert cert['parent_certificate_sha256']==BASEPIN and cert['source_pin']==SOURCEPIN
 assert cert['terms'][:len(B['terms'])]==B['terms']
 assert cert['templates'][:len(B['templates'])]==B['templates']
 roots=['vacuityThroughRetract','conditionalPrecompose','conditionalPostcompose','conditionalIdentity','falsityVacuity']
 assert len(cert['templates'])==88 and cert['roots']==roots
 proved,sizes,depths,counts=replay_rows(cert)
 pool={tuple(t):i for i,t in enumerate(cert['terms'])}
 def con(k,a,b):return pool[(k,a,b)]
 def I(a,b):return con('I',a,b)
 def Q(a,b):return con('Q',a,b)
 def chain(*args):
  r=args[-1]
  for a in reversed(args[:-1]):r=I(a,r)
  return r
 one=pool[('NUM',1)]
 s=proved[roots[0]];z,a,b=s['parameters']
 assert s['output']==chain(I(a,b),I(b,Q(z,b)),Q(z,I(b,a)),a,Q(z,a))
 s=proved[roots[1]];h,a,b,c=s['parameters']
 assert s['output']==chain(I(a,b),chain(h,b,c),h,a,c)
 s=proved[roots[2]];h,a,b,c=s['parameters']
 assert s['output']==chain(I(b,c),chain(h,a,b),h,a,c)
 s=proved[roots[3]];h,a=s['parameters'];assert s['output']==chain(h,a,a)
 s=proved[roots[4]];z,=s['parameters'];assert s['output']==I(one,Q(z,one))
 reach={}
 for root in roots:
  s=proved[root];assert s['guards']==[] and s['disequalities']==[]
  assert all(r['rule'] in ('CALL','MP','H1','H6') for r in s['proof'])
  closure=set()
  def visit(name):
   if name in closure:return
   closure.add(name)
   for row in proved[name]['proof']:
    if row['rule']=='CALL':visit(row['args'][0])
  visit(root)
  rules={r['rule'] for n in closure for r in proved[n]['proof'] if r['rule']!='CALL'}
  assert not rules.intersection({'GEN','HYP','SUBST','GATE'})
  reach[root]={'templates':len(closure),'rules':sorted(rules),'tree_nodes':sizes[root],'tree_depth':depths[root]}
 return {'templates':len(proved),'term_nodes':len(cert['terms']),'roots':reach,'all_row_counts':dict(counts)}

result=check(C)
negative=[]
for mode in ('old_rejected_prefix','new_gen','wrong_h6','wrong_endpoint','extra_guard','reversed_mp','future_call'):
 d=copy.deepcopy(C);s=d['templates'][-5]
 if mode=='old_rejected_prefix':d['parent_certificate_sha256']='c6a6097a79550ce32150a30cd3af8f91eff4c34f01978b9dc1dccd755d423290'
 elif mode=='new_gen':s['proof'][0]['rule']='GEN'
 elif mode=='wrong_h6':
  r=next(r for r in s['proof'] if r['rule']=='H6');r['args'][1],r['args'][2]=r['args'][2],r['args'][1]
 elif mode=='wrong_endpoint':s['output']=s['parameters'][0]
 elif mode=='extra_guard':s['disequalities']=[s['parameters'][:2]]
 elif mode=='reversed_mp':
  r=next(r for r in s['proof'] if r['rule']=='MP');r['args'].reverse()
 else:
  r=next(r for r in s['proof'] if r['rule']=='CALL');r['args'][0]=s['name']
 try:check(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('Corrupted certificate accepted',mode))
result.update(status='INDEPENDENT_NATIVE_RECURSIVE_GLUE_PASS',utc=datetime.now(timezone.utc).isoformat(),certificate_sha256=PIN,parent_sha256=BASEPIN,source_sha256=SOURCEPIN,negative_controls=negative,reader_sha256=hashlib.sha256(reader.read_bytes()).hexdigest(),scope='Finite native proof-DAG replay with quantified reverse premise retained. No new GEN, flat proof expansion, kernel result or full recursion driver.')
(HERE/'native-recursive-glue-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
