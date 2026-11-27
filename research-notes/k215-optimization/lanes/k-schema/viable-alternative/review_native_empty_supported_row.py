"""Independent fully expanded supported-empty-row review; no proof expansion."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,importlib.util
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus'
CP='abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b'
PP='32de16c03f1fd67c9542166c1edefae5bea3f47b51a65f6dbfd33751b2505612'
SP='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
RP='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
def read(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=read(M/'native-empty-supported-row-certificate.json',CP)
P=read(M/'native-as-domain-empty-certificate.json',PP)
reader=E/'review_native_implication_transport.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
core=copy.deepcopy(next(n for n in ast.parse(reader.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='check'))
end=next(i for i,n in enumerate(core.body) if isinstance(n,ast.Assert) and "cert['roots']" in ast.unparse(n.test))
core.name='replay';core.body=core.body[1:end]
class GateRename(ast.NodeTransformer):
 def visit_Constant(self,n):
  return ast.copy_location(ast.Constant(value='GATE_Q218'),n) if n.value=='GATE' else n
core=GateRename().visit(core)
normalizer=ast.parse("""
normal=[];intern={}
for t in terms:
 if t[0] in ('NUM','VAR'): key=tuple(t)
 else:
  a,b=normal[t[1]],normal[t[2]]
  key=('NUM',1) if t[0]=='R' and a==b==intern.get(('NUM',0),-1) else (t[0],a,b)
 if key not in intern:intern[key]=len(intern)
 normal.append(intern[key])
""").body
pos=next(i for i,n in enumerate(core.body) if isinstance(n,ast.FunctionDef) and n.name=='build')
core.body[pos:pos]=normalizer
alias=ast.parse("""
if kind=='CODE_ALIAS_R00':
 assert len(args)==1 and type(args[0]) is int and 0<=args[0]<j
 prior=args[0]
 assert normal[rows[prior]]==normal[row['formula']]
 result=row['formula'];size=rs[prior];depth=rd[prior]
""").body[0]
class Alias(ast.NodeTransformer):
 def visit_If(self,n):
  n=self.generic_visit(n)
  if ast.unparse(n.test)=="kind == 'CALL'":
   out=copy.deepcopy(alias);out.orelse=[n];return out
  return n
core=Alias().visit(core)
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
branches=[(M/'native-empty-row-supported-well-certificate.json','e19d053cbe3fbdd49ef85000a8e6992bc0b5d5968e075240a24ad5c6b8badee8')]
OPS={'I','Q','R','E'}
def mapped_schema(s,mp):
 d=copy.deepcopy(s);d['parameters']=[mp[x] for x in s['parameters']];d['output']=mp[s['output']]
 for k in ('guards','disequalities'):d[k]=[[mp[a],mp[b]] for a,b in s.get(k,[])]
 for r in d['proof']:
  r['formula']=mp[r['formula']];k=r['rule'];a=r['args']
  if k in ('MP','CODE_ALIAS_R00'):pass
  elif k=='CALL':r['args']=[a[0],[mp[x] for x in a[1]],a[2]]
  elif k=='GEN':r['args']=[mp[a[0]],a[1]]
  elif k=='R8':r['args']=[*[mp[x] for x in a[:4]],a[4]]
  else:
   assert k in ('H1','H2','H3','H4','H5','H6','SYM','GATE','GATE_Q218')
   r['args']=[mp[x] for x in a]
 return d

def audit_merge(c):
 assert len(c['templates'])==109 and len(P['templates'])==105
 assert c['templates'][:105]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms']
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
 assert c['templates'][:len(merged)]==merged and len(merged)==106
 return report

SOURCE_DEFINITION=W/'lanes/equality-seed/full-q/concrete-interpretation/supported-relations.txt'
SOURCE_DEFINITION_PIN='cbf348431188c84554d5f0173ca67d45a7a75dc19e11e9bd219273c6609064f6'
assert hashlib.sha256(SOURCE_DEFINITION.read_bytes()).hexdigest()==SOURCE_DEFINITION_PIN

def meanings(c):
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 num=lambda n:pool['NUM',n];op=lambda k,a,b:pool[k,a,b]
 i=lambda a,b:op('I',a,b);q=lambda a,b:op('Q',a,b);r=lambda a,b:op('R',a,b)
 f=num(1);neg=lambda a:i(a,f);ad=lambda a,b:neg(i(a,neg(b)));iff=lambda a,b:ad(i(a,b),i(b,a));ex=lambda x,a:neg(q(x,neg(a)))
 d,w,row,support,pair,u,v,s,t,k,probe=map(num,(1,2,3,4,5,6,7,8,9,10,100))
 D=lambda x:q(w,i(r(d,w),r(x,w)))
 allD=lambda x,A:q(x,i(D(x),A));exD=lambda x,A:ex(x,ad(D(x),A))
 eq=lambda x,y:ad(q(probe,iff(r(x,probe),r(y,probe))),q(probe,iff(r(probe,x),r(probe,y))))
 sing=lambda x,z:allD(k,iff(r(z,k),eq(k,x)))
 double=lambda x,y,z:allD(k,iff(r(z,k),i(neg(eq(k,x)),eq(k,y))))
 paircode=exD(s,exD(t,ad(sing(u,s),ad(double(u,v,t),double(s,t,pair)))))
 empty=allD(pair,neg(r(row,pair)))
 well=allD(pair,allD(u,allD(v,i(ad(r(row,pair),paircode),ad(r(support,u),r(support,v))))))
 app=exD(pair,ad(r(row,pair),paircode));na=allD(u,allD(v,neg(app)));T=ad(D(row),ad(well,na))
 expected_defs={'Pair_uvp':paircode,'Empty_r':empty,'Well_rc':well,'App_ruv':app,'NoApp':na,'SupportedEmptyRow':T}
 assert c['definitions']==expected_defs
 assert c['labels']=={'domain_parameter':1,'domain_binder':2,'row':3,'support':4,'pair':5,'left':6,'right':7,'pair_singleton':8,'pair_doubleton':9,'member_probe':10,'neighborhood_probe':100}
 roots=['emptyRowHasNoApplicationsFixed','emptySupportedRowExistsFixed','everySupportHasEmptyRowFixed'];assert c['roots']==roots
 expected=[i(empty,na),ex(row,T),allD(support,ex(row,T))]
 def fv(j,bound=frozenset()):
  x=ts[j]
  if x[0]=='NUM':assert x[1]==1;return set()
  if x[0]=='I':return fv(x[1],bound)|fv(x[2],bound)
  if x[0]=='Q':assert ts[x[1]][0]=='NUM';return fv(x[2],bound|{ts[x[1]][1]})
  assert x[0]=='R' and ts[x[1]][0]==ts[x[2]][0]=='NUM'
  return {ts[x[1]][1],ts[x[2]][1]}-bound
 fv_results={name:sorted(fv(term)) for name,term in expected_defs.items()}
 assert fv_results=={'Pair_uvp':[1,5,6,7],'Empty_r':[1,3],'Well_rc':[1,3,4],'App_ruv':[1,3,6,7],'NoApp':[1,3],'SupportedEmptyRow':[1,3,4]}
 for j,schema in enumerate(c['templates'][-3:]):
  assert schema['name']==roots[j] and schema['output']==expected[j] and schema['parameters']==[] and schema['guards']==[]
  assert sorted(fv(schema['output']))==[[1,3],[1,4],[1]][j]
  assert all(ts[a][0]==ts[b][0]=='NUM' and ts[a][1]!=ts[b][1] for a,b in schema['disequalities'])
 # The new Well component itself must have its exact expanded endpoint.
 ws=c['templates'][-4];assert ws['name']=='emptyRowHasSupportedWellFixed' and ws['output']==i(empty,well)
 assert ws['parameters']==[] and ws['guards']==[]
 assert all(ts[a][0]==ts[b][0]=='NUM' and ts[a][1]!=ts[b][1] for a,b in ws['disequalities'])
 main=c['templates'][-2]
 calls=[rr for rr in main['proof'] if rr['rule']=='CALL' and rr['args'][0]=='asDomainEmptyAxiom']
 assert len(calls)==1 and calls[0]['args'][1]==[d,row,pair,w] and calls[0]['formula']==ex(row,ad(D(row),empty))
 assert c['templates'][-1]['proof'][-1]['rule']=='GEN' and c['templates'][-1]['proof'][-1]['args'][0]==support
 return {'definition_free_labels':fv_results,'root_free_labels':[[1,3],[1,4],[1]],'guard_counts':[len(s['disequalities']) for s in c['templates'][-4:]],'source_call_args':[1,3,5,2],'new_GEN_rows':sum(rr['rule']=='GEN' for ss in c['templates'][-4:] for rr in ss['proof'])}

merges=audit_merge(C);meaning=meanings(C);proved,sizes,depths,counts=ns['replay'](C)
negative=[]
for j in range(-4,0):
 for g in range(len(C['templates'][j]['disequalities'])):
  d=copy.deepcopy(C);del d['templates'][j]['disequalities'][g]
  try:ns['replay'](d)
  except (AssertionError,KeyError,IndexError,ValueError):negative.append(f'guard_{j}_{g}')
  else:raise AssertionError(('accepted missing guard',j,g))
for mode in ('drop_empty','wrong_source_witness','wrong_support_GEN','source_call_removed','wrong_well_membership','pair_capture','drop_pair_D','new_alias'):
 d=copy.deepcopy(C);ss=d['templates'][-2];ts=d['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 if mode=='drop_empty':d['templates'][-3]['output']=d['definitions']['NoApp']
 elif mode=='wrong_source_witness':next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]=='asDomainEmptyAxiom')['args'][1][1]=ix['NUM',4]
 elif mode=='wrong_support_GEN':d['templates'][-1]['proof'][-1]['args'][0]=ix['NUM',3]
 elif mode=='source_call_removed':next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]=='asDomainEmptyAxiom')['rule']='HYP'
 elif mode=='wrong_well_membership':d['definitions']['Well_rc']=d['definitions']['Empty_r']
 elif mode=='pair_capture':d['labels']['pair_singleton']=6
 elif mode=='drop_pair_D':d['definitions']['Pair_uvp']=d['definitions']['App_ruv']
 else:next(rr for s in d['templates'] for rr in s['proof'] if rr['rule']=='CODE_ALIAS_R00')['args']=[0]
 try:meanings(d);ns['replay'](d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('accepted mutation',mode))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_NATIVE_SUPPORTED_EMPTY_ROW_PASS','certificate_sha256':CP,'parent_sha256':PP,'source_sha256':SP,'source_definition_sha256':SOURCE_DEFINITION_PIN,'reader_sha256':RP,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(proved),'terms':len(C['terms']),'merges':merges,'meaning':meaning,'roots':{n:{'tree_nodes':sizes[n],'tree_depth':depths[n]} for n in C['roots']},'all_rule_counts':dict(counts),'negative_controls':negative,'scope':'Fully expanded initial supported empty relation, not the P/U/D/J arithmetic zero graph or full-Q interpretation.'}
out=H/'native-empty-supported-row-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
