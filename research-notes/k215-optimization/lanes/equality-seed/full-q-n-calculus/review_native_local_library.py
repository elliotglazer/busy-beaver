"""Independent replay of the merged local-library.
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
PIN='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'
BASEPIN='f230da7f8192c70e1829a241ae62ac9b2da7b30e3c27f0480d22ef72361f056e'
SOURCEPIN='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
def loadpin(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
C=loadpin(THEORY/'native-r-only-local-library.json',PIN)
B=loadpin(THEORY/'native-truth-alias-certificate.json',BASEPIN)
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

BRANCHPIN='4b782d298be1a0f7c31545a155bb08e2341a0582b693fe04b959c20ed4d20c30'
MERGEPIN='44787c532489ff877bf8cdb5e15599c1a47c69dbb68d33e01b6244b35896b773'
D=loadpin(THEORY/'native-alpha-assembly-certificate.json',BRANCHPIN)
M=loadpin(THEORY/'native-r-only-local-library-merge.json',MERGEPIN)
def check(cert,receipt=M):
 assert cert['format']=='finite-native-r-only-local-library-v1'
 assert cert['parent_certificate_sha256']==BASEPIN and cert['source_pin']==SOURCEPIN
 assert cert['merged_branch_sha256']==BRANCHPIN
 assert cert['terms'][:len(B['terms'])]==B['terms']
 assert cert['templates'][:len(B['templates'])]==B['templates']
 roots=['truthAliasVacuity','nativeSpecializationQuantifiedInputs','quantifierVacuityQuantifiedInput','nativeAlphaLiftQuantifiedInputs']
 assert len(cert['templates'])==92 and cert['roots']==roots
 pool={tuple(t):i for i,t in enumerate(cert['terms'])}
 mapping=[]
 for t in D['terms']:
  key=tuple(t) if t[0] in ('NUM','VAR') else (t[0],mapping[t[1]],mapping[t[2]])
  mapping.append(pool[key])
 assert receipt['mapping79_terms_to_library']==mapping
 assert receipt['certificate_sha256']==PIN and receipt['parent89_sha256']==BASEPIN and receipt['branch79_sha256']==BRANCHPIN
 def mapped_schema(s):
  q=copy.deepcopy(s)
  q['parameters']=[mapping[t] for t in s['parameters']]
  for key in ('guards','disequalities'):
   if key in s:q[key]=[[mapping[t] for t in pair] for pair in s[key]]
  q['output']=mapping[s['output']]
  for r in q['proof']:
   r['formula']=mapping[r['formula']];a=r['args'];k=r['rule']
   if k=='CALL':a[1]=[mapping[t] for t in a[1]]
   elif k=='MP':pass
   elif k=='GEN':a[0]=mapping[a[0]]
   elif k=='R8':a[:4]=[mapping[t] for t in a[:4]]
   else:
    assert k in ('H1','H2','H3','H4','H5','H6','SYM','GATE')
    r['args']=[mapping[t] for t in a]
  return q
 for i,s in enumerate(D['templates']):
  assert mapped_schema(s)==cert['templates'][i if i<76 else i+13]
 proved,sizes,depths,counts=replay_rows(cert)
 def I(a,b):return pool[('I',a,b)]
 def Q(a,b):return pool[('Q',a,b)]
 def E(a,b):return pool[('E',a,b)]
 def chain(*a):
  r=a[-1]
  for x in reversed(a[:-1]):r=I(x,r)
  return r
 s=proved[roots[1]];x,y,a,b=s['parameters']
 assert s['output']==chain(Q(x,chain(a,E(y,x),b)),Q(x,I(b,Q(x,b))),Q(x,a),b)
 s=proved[roots[2]];x,y,a=s['parameters']
 assert s['output']==chain(Q(x,I(a,Q(y,a))),Q(x,a),Q(y,Q(x,a)))
 s=proved[roots[3]];x,y,a,b=s['parameters']
 assert s['output']==chain(Q(x,I(a,Q(y,a))),Q(y,I(Q(x,a),b)),Q(x,a),Q(y,b))
 for name in roots:
  assert proved[name]['guards']==[] and proved[name]['disequalities']==[]
 return {'templates':len(proved),'term_nodes':len(cert['terms']),'mapped_branch_terms':len(mapping),'added_templates':[t['name'] for t in D['templates'][76:]],'tree_nodes':{n:sizes[n] for n in roots},'tree_depth':{n:depths[n] for n in roots},'all_row_counts':dict(counts)}
result=check(C)
negative=[]
for mode in ('bad_mapping','changed_mp_reference','changed_formula','changed_parameter','wrong_branch_pin','unknown_rule'):
 d=copy.deepcopy(C);m=copy.deepcopy(M);s=d['templates'][-3]
 if mode=='bad_mapping':m['mapping79_terms_to_library'][-1]=0
 elif mode=='changed_mp_reference':
  r=next(r for r in s['proof'] if r['rule']=='MP');r['args'][0]=len(s['proof'])
 elif mode=='changed_formula':s['proof'][0]['formula']=s['parameters'][0]
 elif mode=='changed_parameter':s['parameters'][0]=s['parameters'][1]
 elif mode=='wrong_branch_pin':d['merged_branch_sha256']=BASEPIN
 else:s['proof'][0]['rule']='SUBST'
 try:check(d,m)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('Bad merge accepted',mode))
result.update(status='INDEPENDENT_NATIVE_MERGED_LIBRARY_PASS',utc=datetime.now(timezone.utc).isoformat(),certificate_sha256=PIN,parent89_sha256=BASEPIN,branch79_sha256=BRANCHPIN,merge_receipt_sha256=MERGEPIN,source_sha256=SOURCEPIN,negative_controls=negative,scope='Independent structural map reconstruction and all92-template native replay; no recursive driver or numeric conversion assumption.')
(HERE/'native-local-library-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
