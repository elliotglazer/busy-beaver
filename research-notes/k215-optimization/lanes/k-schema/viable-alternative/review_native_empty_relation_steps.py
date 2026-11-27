"""Independent empty relation equality/subset review; compact DAG only."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,importlib.util
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus'
CP='3a96d02917ebb590d17df2fb56e29a675efd4f0b967415db85ffcc7f1ba23142'
PP='abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b'
SP='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
RP='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
def read(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=read(E/'native-empty-relation-equality-certificate.json',CP)
P=read(M/'native-empty-supported-row-certificate.json',PP)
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
SUBPIN='a3338054872fdf2839bb862761379229437eb6135f505c62f0fa848a35637b18'
S=read(M/'native-empty-supported-subset-certificate.json',SUBPIN)
source=W/'lanes/equality-seed/full-q/concrete-interpretation/supported-relations.txt';SOURCEPIN='cbf348431188c84554d5f0173ca67d45a7a75dc19e11e9bd219273c6609064f6';assert hashlib.sha256(source.read_bytes()).hexdigest()==SOURCEPIN

def check(c,which):
 assert c['parent_certificate_sha256']==PP
 assert c['templates'][:109]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms']
 assert len(c['templates'])==(110 if which=='equality' else 111)
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 op=lambda k,a,b:pool[k,a,b];num=lambda n:pool['NUM',n]
 i=lambda a,b:op('I',a,b);q=lambda a,b:op('Q',a,b);r=lambda a,b:op('R',a,b)
 f=num(1);neg=lambda a:i(a,f);ad=lambda a,b:neg(i(a,neg(b)));iff=lambda a,b:ad(i(a,b),i(b,a));ex=lambda x,a:neg(q(x,neg(a)))
 d,w,row,c0,p,u,v,s,t,k,pr=map(num,(1,2,3,4,5,6,7,8,9,10,100));other=num(11)
 D=lambda x:q(w,i(r(d,w),r(x,w)));allD=lambda x,A:q(x,i(D(x),A));exD=lambda x,A:ex(x,ad(D(x),A))
 eq=lambda x,y:ad(q(pr,iff(r(x,pr),r(y,pr))),q(pr,iff(r(pr,x),r(pr,y))))
 sing=lambda x,z:allD(k,iff(r(z,k),eq(k,x)))
 double=lambda x,y,z:allD(k,iff(r(z,k),i(neg(eq(k,x)),eq(k,y))))
 Pair=exD(s,exD(t,ad(sing(u,s),ad(double(u,v,t),double(s,t,p)))))
 App=lambda x:exD(p,ad(r(x,p),Pair));NoApp=lambda x:allD(u,allD(v,neg(App(x))))
 Well=lambda x,y:allD(p,allD(u,allD(v,i(ad(r(x,p),Pair),ad(r(y,u),r(y,v))))))
 empty=allD(p,neg(r(row,p)));olddefs={'Pair_uvp':Pair,'Empty_r':empty,'Well_rc':Well(row,c0),'App_ruv':App(row),'NoApp':NoApp(row),'SupportedEmptyRow':ad(D(row),ad(Well(row,c0),NoApp(row)))}
 assert olddefs==P['definitions']
 assert all(c['definitions'][key]==value for key,value in olddefs.items())
 @lru_cache(None)
 def fv(j):
  a=ts[j]
  if a[0]=='NUM':assert a[1]==1;return frozenset()
  if a[0]=='I':return fv(a[1])|fv(a[2])
  if a[0]=='Q':assert ts[a[1]][0]=='NUM';return fv(a[2])-{ts[a[1]][1]}
  assert a[0]=='R' and ts[a[1]][0]==ts[a[2]][0]=='NUM';return frozenset((ts[a[1]][1],ts[a[2]][1]))
 if which=='equality':
  EQ=allD(u,allD(v,iff(App(row),App(other))))
  defs={**olddefs,'App_suv':App(other),'NoApp_s':NoApp(other),'EqRel_rs':EQ}
  labels={**P['labels'],'other_row':11};roots=['emptyApplicationsGiveRelationEqualityFixed']
  expected=[i(NoApp(row),i(NoApp(other),EQ))];free=[[1,3,11]];guards=[set()]
 else:
  support=num(12);sub=allD(u,allD(v,i(App(other),App(row))))
  defs={**olddefs,'OtherApp':App(other),'OtherNoApp':NoApp(other),'OtherWell':Well(other,support),'OtherSubsetOriginal':sub}
  labels={**P['labels'],'other_row':11,'other_support':12};roots=['emptyRelationHasOnlyEmptySubrelationsFixed','emptyRelationSupportedSubsetClosureFixed']
  expected=[i(NoApp(row),i(sub,NoApp(other))),i(NoApp(row),allD(other,allD(support,i(Well(other,support),i(sub,NoApp(other))))))]
  free=[[1,3,11],[1,3]];guards=[set(),{frozenset((num(z),num(a))) for z in (11,12) for a in (1,2,3,5,6,7,8,9,10,100)}]
 assert c['definitions']==defs and c['labels']==labels and c['roots']==roots
 new=c['templates'][109:]
 for z,sc in enumerate(new):
  assert sc['name']==roots[z] and not sc['parameters'] and not sc['guards'] and sc['output']==expected[z]
  assert sorted(fv(sc['output']))==free[z]
  assert {frozenset(x) for x in sc['disequalities']}==guards[z] and len(sc['disequalities'])==len(guards[z])
  assert all(ts[a][0]==ts[b][0]=='NUM' and ts[a][1]!=ts[b][1] for a,b in sc['disequalities'])
  assert not any(rr['rule']=='CODE_ALIAS_R00' for rr in sc['proof'])
 done,sizes,depths,counts=ns['replay'](c)
 reached=set();primitives=set()
 def visit(name,j):
  if (name,j) in reached:return
  reached.add((name,j));rr=done[name]['proof'][j]
  if rr['rule']=='CALL':name1=rr['args'][0];visit(name1,done[name1]['endpoint'])
  else:
   primitives.add(rr['rule'])
   if rr['rule']=='MP':
    for k in rr['args']:visit(name,k)
   elif rr['rule']=='GEN':visit(name,rr['args'][1])
 for name in roots:visit(name,done[name]['endpoint'])
 # These are conditional prerequisites, not new existential witness suppliers.
 assert not ({'asDomainEmptyAxiom','emptySupportedRowExistsFixed','everySupportHasEmptyRowFixed'}&{x[0] for x in reached})
 return {'templates':len(done),'terms':len(ts),'roots':{n:{'rows':len(done[n]['proof']),'tree_nodes':sizes[n],'tree_depth':depths[n]} for n in roots},'free_labels':free,'guard_counts':[len(g) for g in guards],'new_GEN_count':sum(rr['rule']=='GEN' for sc in new for rr in sc['proof']),'reachable_rows':len(reached),'reachable_rules':sorted(primitives),'constructs_new_witness':False}

results={}
for which,c in [('equality',C),('subset',S)]:
 result=check(c,which);negative=[]
 for mode in ('drop_first','drop_second','wrong_GEN','self_MP','HYP','wrong_Pair','wrong_labels','wrong_definition'):
  b=copy.deepcopy(c);sc=b['templates'][109];ts=b['terms']
  if mode=='drop_first':sc['output']=ts[sc['output']][2]
  elif mode=='drop_second':
   out=ts[sc['output']];inner=ts[out[2]];ts.append(['I',out[1],inner[2]]);sc['output']=len(ts)-1
  elif mode=='wrong_GEN':next(rr for rr in sc['proof'] if rr['rule']=='GEN')['args'][0]=next(j for j,t in enumerate(ts) if t==['NUM',5])
  elif mode=='self_MP':
   j,rr=next((j,rr) for j,rr in enumerate(sc['proof']) if rr['rule']=='MP');rr['args'][0]=j
  elif mode=='HYP':sc['proof'][0]['rule']='HYP'
  elif mode=='wrong_Pair':b['definitions']['Pair_uvp']=b['definitions']['App_ruv']
  elif mode=='wrong_labels':b['labels']['other_row']=8
  else:b['definitions']['EqRel_rs' if which=='equality' else 'OtherSubsetOriginal']=b['definitions']['NoApp']
  try:check(b,which)
  except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
  else:raise AssertionError((which,mode))
 if which=='subset':
  for j in range(20):
   b=copy.deepcopy(c);del b['templates'][-1]['disequalities'][j]
   try:ns['replay'](b)
   except (AssertionError,KeyError,IndexError,ValueError):negative.append('missing_guard_'+str(j))
   else:raise AssertionError(('accepted missing subset guard',j))
 result['negative_controls']=negative;results[which]=result
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EMPTY_RELATION_STEPS_PASS','equality_certificate_sha256':CP,'subset_certificate_sha256':SUBPIN,'parent_sha256':PP,'source_definition_sha256':SOURCEPIN,'reader_sha256':RP,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'results':results,'scope':'Conditional initial-relation EqRel/subset prerequisites only. No new witness, cardinal EqD, P/U/D/J membership or kernel theorem.'}
pout=H/'empty-relation-steps-independent-check.json';assert not pout.exists();pout.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
