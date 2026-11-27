"""Independent actual adjunction witness replay; no proof-tree expansion."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,importlib.util
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus'
CP='b027bd980db2bb635dcaa65a7b8fc22382a53ca8d8953bad97839ba99a95c7dd'
PP='f8a7a36dc8e3eea65d6f5515a126f1c62835d6a884e48e026d9d86cd11f9d3cd'
SP='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
RP='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
def read(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=read(M/'native-q218-adjunction-exists-certificate.json',CP)
P=read(M/'native-q218-neighborhood-cadj-certificate.json',PP)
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
branches=[(M/'native-positive-complement-certificate.json','a6b45372c1d9a252d12f10410f3f2e5d47687852af5c5f0f18d0e4ece0984cb5'),(M/'native-matching-binder-adjunction-certificate.json','ce9ea11ccb803880887645f563a9e8b606c23d4f048c5db7389cc11a13229a9a'),(M/'native-complement-domain-binder-alignment-certificate.json','913f12a785209fec270615c557c19486a5d72edf1a04734d6654f463a3e04708')]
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
 assert len(c['templates'])==127 and len(P['templates'])==111
 assert c['templates'][:111]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms']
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
 assert c['templates'][:len(merged)]==merged and len(merged)==125
 return report

def meanings(c):
 ts=c['terms'];ix={tuple(t):i for i,t in enumerate(ts)}
 def op(k,a,b):return ix[k,a,b]
 i=lambda a,b:op('I',a,b);q=lambda a,b:op('Q',a,b);r=lambda a,b:op('R',a,b);e=lambda a,b:op('E',a,b)
 f=ix['NUM',1];zero=ix['NUM',0];neg=lambda a:i(a,f);ad=lambda a,b:neg(i(a,neg(b)));iff=lambda a,b:ad(i(a,b),i(b,a));ex=lambda x,a:neg(q(x,neg(a)))
 nb=lambda a,b,v:ad(q(v,iff(r(a,v),r(b,v))),q(v,iff(r(v,a),r(v,b))))
 helper,main=c['templates'][-2:]
 assert c['roots']==['conditionalExistentialMapWithVacuity','nativeNeighborhoodAdjunctionExists']
 assert [helper['name'],main['name']]==c['roots']
 z,h,A,B=helper['parameters'];assert [ts[x] for x in helper['parameters']]==[['VAR','ConditionalExistsMap',x] for x in ('z','h','A','B')]
 expected=i(q(z,i(h,i(A,B))),i(i(h,q(z,h)),i(h,i(ex(z,A),ex(z,B)))))
 assert helper['output']==expected and not helper['guards'] and not helper['disequalities']
 a,b,v=main['parameters'];assert [ts[x] for x in main['parameters']]==[['VAR','NativeAdjunction',x] for x in ('a','b','v')]
 cc=e(a,a);s=r(a,a);u=r(cc,b);zz=e(cc,b);n=nb(u,b,v)
 comp=ad(i(neg(r(a,s)),r(cc,s)),i(r(cc,s),neg(r(a,s))))
 HC=q(s,comp);HD=q(u,ad(i(i(r(cc,u),n),r(zz,u)),i(r(zz,u),i(r(cc,u),n))))
 HA=q(u,ad(i(i(neg(r(a,u)),n),r(zz,u)),i(r(zz,u),i(neg(r(a,u)),n))))
 goal=ex(zz,HA);assert main['output']==goal and not main['guards']
 guard_set={frozenset(p) for p in main['disequalities']}
 expected_guards=[(zero,a),(a,cc),(a,s),(a,u),(a,zz),(b,v),(b,cc),(b,u),(v,cc),(v,u),(v,zz),(cc,s),(cc,u),(cc,zz),(s,u),(s,zz),(u,zz)]
 assert len(main['disequalities'])==17 and guard_set=={frozenset(p) for p in expected_guards}
 calls=[(rr['args'][0],rr['args'][1]) for rr in main['proof'] if rr['rule']=='CALL']
 assert ('nativePositiveComplementExists',[a]) in calls
 assert ('sourceNeighborhoodCadj',[cc,b,v]) in calls
 assert ('complementBinderAlignment',[a,cc,s,u]) in calls
 assert ('matchingBinderAdjunction',[a,b,cc,zz,u,v]) in calls
 assert ('conditionalExistentialMapWithVacuity',[zz,HC,HD,HA]) in calls
 assert ('existsElimQuantifiedVacuity',[cc,HC,goal]) in calls
 # Require actual closed vacuity and mapped conclusions among the produced rows.
 required=[i(HC,q(zz,HC)),i(goal,q(cc,goal)),i(HC,goal),q(cc,i(HC,goal))]
 assert all(any(rr['formula']==x for rr in main['proof']) for x in required)
 def labels(av,bv,vv):
  env={a:av,b:bv,v:vv}
  @lru_cache(None)
  def ev(j):
   if j in env:return env[j]
   t=ts[j]
   if t[0]=='NUM':return t[1]
   assert t[0] in OPS
   x,y=ev(t[1]),ev(t[2]);assert max(x.bit_length(),y.bit_length())<=64
   if t[0]=='Q':x,y=y,x
   return 2*(x+y)*(x+y+1)+4*y+{'I':0,'R':1,'Q':2,'E':3}[t[0]]
  values={k:ev(j) for k,j in {'a':a,'b':b,'s':s,'c':cc,'u':u,'z':zz,'v':v}.items()}
  assert all(ev(x)!=ev(y) for x,y in main['disequalities'])
  return values
 exv=labels(1,2,936);assert exv=={'a':1,'b':2,'s':17,'c':19,'u':933,'z':935,'v':936}
 cases=0
 for av in range(1,20):
  sv=8*av*av+8*av+1;cv=sv+2
  for bv in sorted({0,1,2,cv-1}):
   uv=2*(cv+bv)*(cv+bv+1)+4*bv+1;zv=uv+2
   labels(av,bv,zv+1);cases+=1
 return {'new_row_counts':[len(helper['proof']),len(main['proof'])],'example':exv,'guard_count':17,'label_family_checks':cases,'closed_vacuity_formulas_present':len(required),'new_GEN_rows':sum(rr['rule']=='GEN' for ss in (helper,main) for rr in ss['proof'])}

merges=audit_merge(C);semantic=meanings(C);proved,sizes,depths,counts=ns['replay'](C)
negative=[]
for j in range(17):
 d=copy.deepcopy(C);del d['templates'][-1]['disequalities'][j]
 try:ns['replay'](d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('guard_'+str(j))
 else:raise AssertionError(('accepted missing guard',j))
for mode in ('drop_vacuity','wrong_complement','wrong_cadj','wrong_goal','wrong_GEN','future_GEN','alias_self','alias_nonzero','open_HYP','old_gate'):
 d=copy.deepcopy(C);ss=d['templates'][-1]
 if mode=='drop_vacuity':
  ss=d['templates'][-2];out=d['terms'][ss['output']];ss['output']=d['terms'][out[2]][2]
 elif mode in ('wrong_complement','wrong_cadj'):
  name='nativePositiveComplementExists' if mode=='wrong_complement' else 'sourceNeighborhoodCadj';rr=next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]==name);rr['args'][1][0]=ss['parameters'][1]
 elif mode=='wrong_goal':ss['output']=ss['parameters'][0]
 elif mode=='wrong_GEN':next(rr for rr in ss['proof'] if rr['rule']=='GEN')['args'][0]=ss['parameters'][0]
 elif mode=='future_GEN':
  j,rr=next((j,rr) for j,rr in enumerate(ss['proof']) if rr['rule']=='GEN');rr['args'][1]=j
 elif mode=='alias_self':
  aa=next(s for s in d['templates'] if any(rr['rule']=='CODE_ALIAS_R00' for rr in s['proof']));j,rr=next((j,rr) for j,rr in enumerate(aa['proof']) if rr['rule']=='CODE_ALIAS_R00');rr['args']=[j]
 elif mode=='alias_nonzero':
  rr=next(rr for aa in d['templates'] for rr in aa['proof'] if rr['rule']=='CODE_ALIAS_R00');rr['formula']=d['templates'][0]['parameters'][0]
 elif mode=='open_HYP':ss['proof'][0]['rule']='HYP'
 else:next(rr for aa in d['templates'] for rr in aa['proof'] if rr['rule']=='GATE_Q218')['rule']='GATE'
 try:ns['replay'](d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('accepted mutation',mode))
# Extend the finite profile analyzer by a zero-row alias case, never tree-expand.
analyzer=M/'measure-native-template-size.py';src=analyzer.read_text()
old="   elif op=='R8':"
new="""   elif op=='CODE_ALIAS_R00':
    assert len(args)==1 and type(args[0]) is int and 0<=args[0]<j
    trees.append(trees[args[0]]);treedepths.append(treedepths[args[0]])
   elif op=='R8':"""
assert src.count(old)==1;src=src.replace(old,new);aenv={'__file__':str(analyzer),'__name__':'review_only'};exec(compile(src,str(analyzer)+'+alias-count','exec'),aenv)
c=copy.deepcopy(C)
for ss in c['templates']:
 for rr in ss['proof']:
  if rr['rule']=='GATE_Q218':rr['rule']='GATE'
measurement=aenv['measure'](c)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_Q218_ADJUNCTION_EXISTS_PASS','certificate_sha256':CP,'parent_sha256':PP,'source_sha256':SP,'reader_sha256':RP,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(proved),'terms':len(C['terms']),'merges':merges,'semantics':semantic,'roots':{n:{'tree_nodes':sizes[n],'tree_depth':depths[n]} for n in C['roots']},'all_rule_counts':dict(counts),'negative_controls':negative,'size_analyzer_sha256':hashlib.sha256(analyzer.read_bytes()).hexdigest(),'measurement':{k:measurement[k] for k in ('safe_subset_C','safe_subset_d','max_expanded_linear_rows','max_endpoint_tree_nodes','max_intermediate_tree_nodes')},'scope':'Actual unrestricted native neighborhood-adjunction witness, not D-restricted AS, full Q, or kernel theorem.'}
out=H/'native-adjunction-exists-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
