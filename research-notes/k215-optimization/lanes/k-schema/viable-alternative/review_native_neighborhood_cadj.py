"""Independent Q218 neighborhood-CADJ replay and exact merge audit; no expansion."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,importlib.util
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus'
CP='f8a7a36dc8e3eea65d6f5515a126f1c62835d6a884e48e026d9d86cd11f9d3cd'
PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
SP='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
RP='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
def read(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=read(M/'native-q218-neighborhood-cadj-certificate.json',CP)
P=read(M/'native-r-only-library-q218.json',PP)
reader=E/'review_native_implication_transport.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
core=copy.deepcopy(next(n for n in ast.parse(reader.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='check'))
end=next(i for i,n in enumerate(core.body) if isinstance(n,ast.Assert) and "cert['roots']" in ast.unparse(n.test))
core.name='replay';core.body=core.body[1:end]
class GateRename(ast.NodeTransformer):
 def visit_Constant(self,n):
  return ast.copy_location(ast.Constant(value='GATE_Q218'),n) if n.value=='GATE' else n
core=GateRename().visit(core)
core.body.append(ast.Return(ast.Tuple(elts=[ast.Name(id=x,ctx=ast.Load()) for x in ('proved','sizes','maxdepth','counts')],ctx=ast.Load())))
ns={'lru_cache':lru_cache,'Counter':Counter}
exec(compile(ast.fix_missing_locations(ast.Module(body=[core],type_ignores=[])),str(reader),'exec'),ns)
def I(a,b):return ['I',a,b]
def Q(x,a):return ['Q',x,a]
def R(a,b):return ['R',a,b]
def Eq(a,b):return ['E',a,b]
def N(a):return I(a,'F')
def And(a,b):return N(I(a,N(b)))
def Ex(x,a):return N(Q(x,N(a)))
def gate(a,b,c):
 z=Eq(a,b);u=R(a,b);out=R(z,u);body=I(R(a,u),Eq(u,b))
 cadj=Ex(z,Q(u,And(I(body,out),I(out,body))))
 return N(I(cadj,I(I(Eq(a,b),Q(c,Eq(a,b))),N(I(R(a,b),Q(c,R(a,b)))))))
ns['expected_gate']=gate
A=read(H/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29')
assert A['sources']['218']['source_sha256']==SP and A['sources']['218']['forms'][1]==gate('a','b','c')
assert hashlib.sha256((W/'lanes/q-machine/viable-alternative/q-full218/source.sites.json').read_bytes()).hexdigest()==SP
branches=[(H/'native-neighborhood-equivalence.json','f54e616f22a62e3e83be91c18a76887781742684e99993be8947e9ad610a8cef'),(H/'native-neighborhood-congruence.json','821c5cb2718fd75dfcd17b921c26471d4a2cda9f0c407f7b71679565f42504b2'),(M/'native-raw-cadj-pointed-member-certificate.json','4882327099cc134fd6ac667022280f7129c94f249ec5364fc161fb9dd9f296c9'),(M/'native-e-neighborhood-cadj-bounds-certificate.json','9e67d9be6547a2c9cecd31a32088e73c4d0affb1730bedc1e872ece93d71b020')]
OPS={'I','Q','R','E'}
def mapped_schema(s,mp):
 d=copy.deepcopy(s);d['parameters']=[mp[x] for x in s['parameters']];d['output']=mp[s['output']]
 for k in ('guards','disequalities'):d[k]=[[mp[a],mp[b]] for a,b in s.get(k,[])]
 for r in d['proof']:
  r['formula']=mp[r['formula']];k=r['rule'];a=r['args']
  if k=='MP':pass
  elif k=='CALL':r['args']=[a[0],[mp[x] for x in a[1]],a[2]]
  elif k=='GEN':r['args']=[mp[a[0]],a[1]]
  elif k=='R8':r['args']=[*[mp[x] for x in a[:4]],a[4]]
  else:
   assert k in ('H1','H2','H3','H4','H5','H6','SYM','GATE','GATE_Q218')
   r['args']=[mp[x] for x in a]
 return d

def audit_merge(c):
 assert len(c['templates'])==111 and len(P['templates'])==95
 assert c['templates'][:95]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms']
 assert c['parent_certificate_sha256']==PP
 pool={tuple(t):i for i,t in enumerate(c['terms'])};merged=list(P['templates']);known={s['name']:s for s in merged};report=[]
 for path,pin in branches:
  b=read(path,pin);mp={}
  for j,t in enumerate(b['terms']):mp[j]=pool[(t[0],mp[t[1]],mp[t[2]]) if t[0] in OPS else tuple(t)]
  added=[]
  for s in b['templates']:
   t=mapped_schema(s,mp)
   if t['name'] in known:
    assert all(t[k]==known[t['name']].get(k,[]) for k in ('parameters','output','guards','disequalities'))
   else:
    assert all(r['rule']!='GATE' for r in t['proof'])
    known[t['name']]=t;merged.append(t);added.append(t['name'])
  report.append({'sha256':pin,'mapped_terms':len(mp),'added':added})
 assert c['templates'][:len(merged)]==merged and len(merged)==109
 return report

def meanings(c):
 ts=c['terms'];ix={tuple(t):i for i,t in enumerate(ts)}
 def op(k,a,b):return ix[k,a,b]
 i=lambda a,b:op('I',a,b);q=lambda a,b:op('Q',a,b);r=lambda a,b:op('R',a,b);e=lambda a,b:op('E',a,b)
 f=ix['NUM',1];n=lambda a:i(a,f);ad=lambda a,b:n(i(a,n(b)));iff=lambda a,b:ad(i(a,b),i(b,a));ex=lambda x,a:n(q(x,n(a)))
 nb=lambda a,b,v:ad(q(v,iff(r(a,v),r(b,v))),q(v,iff(r(v,a),r(v,b))))
 rows=c['templates'];s,t=rows[-2:];assert c['roots']==['rawCadjNeighborhoodMatrix','sourceNeighborhoodCadj']
 assert [x['name'] for x in rows[-2:]]==c['roots']
 a,b,z,u,v=s['parameters'];assert [ts[x] for x in s['parameters']]==[['VAR','NeighborhoodCADJ',x] for x in ('a','b','z','u','v')]
 raw=ad(i(i(r(a,u),e(u,b)),r(z,u)),i(r(z,u),i(r(a,u),e(u,b))))
 target=ad(i(i(r(a,u),nb(u,b,v)),r(z,u)),i(r(z,u),i(r(a,u),nb(u,b,v))))
 assert s['output']==i(q(u,raw),q(u,target)) and not s['guards']
 assert s['disequalities']==[[u,z],[u,b],[v,z],[v,b],[v,u]]
 # The crucial intermediate statement must be an actual proved row.
 crucial=i(q(u,raw),q(u,i(nb(u,b,v),r(z,u))))
 hits=[j for j,x in enumerate(s['proof']) if x['formula']==crucial];assert hits
 aa,bb,vv=t['parameters'];assert [ts[x] for x in t['parameters']]==[['VAR','SourceNeighborhoodCADJ',x] for x in ('a','b','v')]
 zz=e(aa,bb);uu=r(aa,bb);nnb=nb(uu,bb,vv)
 expected=ex(zz,q(uu,ad(i(i(r(aa,uu),nnb),r(zz,uu)),i(r(zz,uu),i(r(aa,uu),nnb)))))
 assert t['output']==expected and not t['guards']
 assert t['disequalities']==[[uu,zz],[uu,bb],[vv,zz],[vv,bb],[vv,uu],[vv,aa]]
 # No primitive equality atom occurs in the formula body. E remains a label term.
 def formula_atoms(j):
  x=ts[j]
  if x[0]=='Q':return formula_atoms(x[2])
  if x[0]=='I':return formula_atoms(x[1])+formula_atoms(x[2])
  if x[0]=='NUM':return []
  assert x[0] in ('R','E');return [x[0]]
 assert 'E' not in formula_atoms(expected)
 return {'matrix_rows':len(s['proof']),'source_rows':len(t['proof']),'crucial_quantified_point_rows':hits,'new_gen_count':sum(x['rule']=='GEN' for a in (s,t) for x in a['proof'])}

merges=audit_merge(C);semantic=meanings(C);proved,sizes,depths,counts=ns['replay'](C)
reachable=set();primitives=set()
def visit(n,j):
 if (n,j) in reachable:return
 reachable.add((n,j));r=proved[n]['proof'][j];kind=r['rule']
 if kind=='CALL':k=r['args'][0];visit(k,proved[k]['endpoint'])
 else:
  primitives.add(kind)
  if kind=='MP':
   for a in r['args']:visit(n,a)
  elif kind=='GEN':visit(n,r['args'][1])
for n in C['roots']:visit(n,proved[n]['endpoint'])
assert 'GATE' not in primitives and not primitives&{'HYP','SUBST','CODE_ALIAS_R00'}
# All mathematical tree counts are integers only, never expanded proof objects.
negative=[]
for root in (-2,-1):
 for index in range(len(C['templates'][root]['disequalities'])):
  d=copy.deepcopy(C);del d['templates'][root]['disequalities'][index]
  try:ns['replay'](d)
  except (AssertionError,KeyError,IndexError,ValueError):negative.append(f'guard_{root}_{index}')
  else:raise AssertionError(('accepted missing guard',root,index))
for mode in ('wrong_output','last_gen_binder','future_gen','hyp','old_gate','bad_memvac','wrong_import'):
 d=copy.deepcopy(C);s=d['templates'][-2]
 if mode=='wrong_output':s['output']=s['parameters'][0]
 elif mode=='last_gen_binder':[r for r in d['templates'][-1]['proof'] if r['rule']=='GEN'][-1]['args'][0]=d['templates'][-1]['parameters'][0]
 elif mode=='future_gen':
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='GEN');r['args'][1]=j
 elif mode=='hyp':s['proof'][0]['rule']='HYP'
 elif mode=='old_gate':next(r for s in d['templates'] for r in s['proof'] if r['rule']=='GATE_Q218')['rule']='GATE'
 elif mode=='bad_memvac':
  r=next(r for r in s['proof'] if r['rule']=='CALL' and r['args'][0]=='primitiveMembershipVacuity');r['args'][1][-1]=s['parameters'][0]
 else:d['templates'][95]['proof'][0]['formula']=d['templates'][95]['parameters'][0]
 try:ns['replay'](d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('accepted mutation',mode))
# Independent finite profile analysis, with the sole GATE spelling adapted.
analyzer=M/'measure-native-template-size.py';spec=importlib.util.spec_from_file_location('size_cadj',analyzer);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
d=copy.deepcopy(C)
for s in d['templates']:
 for r in s['proof']:
  if r['rule']=='GATE_Q218':r['rule']='GATE'
measured=m.measure(d)
assert measured['safe_subset_C']<2**26 and measured['safe_subset_d']==54
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_Q218_NEIGHBORHOOD_CADJ_PASS','certificate_sha256':CP,'parent_sha256':PP,'source_sha256':SP,'reader_sha256':RP,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(proved),'terms':len(C['terms']),'merges':merges,'semantics':semantic,'roots':{n:{'tree_nodes':sizes[n],'tree_depth':depths[n]} for n in C['roots']},'reachable_compact_rows':len(reachable),'reachable_rules':sorted(primitives),'all_rule_counts':dict(counts),'negative_controls':negative,'size_analyzer_sha256':hashlib.sha256(analyzer.read_bytes()).hexdigest(),'measurement':{k:measured[k] for k in ('safe_subset_C','safe_subset_d','max_expanded_linear_rows','max_endpoint_tree_nodes','max_intermediate_tree_nodes')},'scope':'Finite native source proof plus bounded compact replay. No expanded proof, kernel theorem, or full AS/Q interpretation.'}
out=H/'native-neighborhood-cadj-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
