"""Independent arbitrary supported-filter witness audit; no expansion."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,importlib.util
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus'
CP='52cdd41dd8fd8322e5424f6b2484f3996aef5ba18b08b857c3d3ffac555797b9'
PP='abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b'
SP='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
RP='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
def read(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=read(M/'native-empty-supported-filter-certificate.json',CP)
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
OPS={'I','Q','R','E'}
imports=[('native-as-domain-nonempty-certificate.json','8bebd7a3e8f9246074688ecec2c35e646d119305b8bebc2dd53d8775128753e2',{'asDomainContainsParameter','asDomainEqualityWitnessTransport','asDomainNonempty'},{},''),('native-q218-adjunction-exists-certificate.json','b027bd980db2bb635dcaa65a7b8fc22382a53ca8d8953bad97839ba99a95c7dd',{'conditionalExistentialMapWithVacuity'},{},''),('native-empty-row-supported-well-certificate.json','e19d053cbe3fbdd49ef85000a8e6992bc0b5d5968e075240a24ad5c6b8badee8',{'emptyRowHasSupportedWellFixed'},{4:14},'Support14')]
def import_audit(c):
 assert c['parent_certificate_sha256']==PP and len(c['templates'])==116
 assert c['templates'][:109]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms']
 pool={tuple(t):j for j,t in enumerate(c['terms'])};merged=list(P['templates']);report=[]
 for filename,pin,names,repl,suffix in imports:
  old=read(M/filename,pin);mapping={}
  for j,t in enumerate(old['terms']):
   key=('NUM',repl.get(t[1],t[1])) if t[0]=='NUM' else (t[0],mapping[t[1]],mapping[t[2]]) if t[0] in OPS else tuple(t)
   mapping[j]=pool[key]
  added=[]
  for sc in old['templates']:
   if sc['name'] not in names:continue
   z=copy.deepcopy(sc);z['name']+=suffix;z['parameters']=[mapping[x] for x in sc['parameters']];z['output']=mapping[sc['output']]
   for k in ('guards','disequalities'):z[k]=[[mapping[a],mapping[b]] for a,b in sc.get(k,[])]
   for rr in z['proof']:
    rr['formula']=mapping[rr['formula']];k=rr['rule'];a=rr['args']
    if k=='CALL':rr['args']=[a[0]+suffix if a[0] in names else a[0],[mapping[x] for x in a[1]],a[2]]
    elif k in ('MP','CODE_ALIAS_R00'):pass
    elif k=='GEN':rr['args']=[mapping[a[0]],a[1]]
    elif k=='R8':rr['args']=[*[mapping[x] for x in a[:4]],a[4]]
    else:assert k in ('H1','H2','H3','H4','H5','H6','SYM');rr['args']=[mapping[x] for x in a]
   merged.append(z);added.append(z['name'])
  report.append({'sha256':pin,'added':added,'literal_replacement':repl})
 assert len(merged)==114 and c['templates'][:114]==merged
 return report

def meanings(c):
 ts=c['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 num=lambda n:ix['NUM',n];op=lambda k,a,b:ix[k,a,b]
 i=lambda a,b:op('I',a,b);q=lambda a,b:op('Q',a,b);r=lambda a,b:op('R',a,b)
 f=num(1);neg=lambda a:i(a,f);ad=lambda a,b:neg(i(a,neg(b)));iff=lambda a,b:ad(i(a,b),i(b,a));ex=lambda x,a:neg(q(x,neg(a)))
 d,w,row,oldc,p,u,v,ps,pt,k,pr,bound,support=map(num,(1,2,3,4,5,6,7,8,9,10,100,11,14))
 D=lambda x:q(w,i(r(d,w),r(x,w)));allD=lambda x,A:q(x,i(D(x),A));exD=lambda x,A:ex(x,ad(D(x),A))
 eq=lambda x,y:ad(q(pr,iff(r(x,pr),r(y,pr))),q(pr,iff(r(pr,x),r(pr,y))))
 sing=lambda x,z:allD(k,iff(r(z,k),eq(k,x)))
 dbl=lambda x,y,z:allD(k,iff(r(z,k),i(neg(eq(k,x)),eq(k,y))))
 pair=exD(ps,exD(pt,ad(sing(u,ps),ad(dbl(u,v,pt),dbl(ps,pt,p)))))
 app=lambda x:exD(p,ad(r(x,p),pair));noapp=lambda x:allD(u,allD(v,neg(app(x))))
 well=lambda x,y:allD(p,allD(u,allD(v,i(ad(r(x,p),pair),ad(r(y,u),r(y,v))))))
 empty=allD(p,neg(r(row,p)));G=ix['VAR','emptyFilter','G']
 filt=allD(u,allD(v,iff(app(row),ad(app(bound),G))))
 supportbody=ad(D(support),ad(well(row,support),filt));rowbody=ad(D(row),ex(support,supportbody))
 expected_defs={**P['definitions'],'BoundApp':app(bound),'BoundNoApp':noapp(bound),'WitnessWell':well(row,support),'FilterMatrixParameter':G,'FilterIdentity':filt,'FilterSupportBody':supportbody,'FilterRowBody':rowbody}
 assert pair==P['definitions']['Pair_uvp'] and app(row)==P['definitions']['App_ruv'] and noapp(row)==P['definitions']['NoApp'] and empty==P['definitions']['Empty_r']
 assert c['definitions']==expected_defs and c['labels']=={**P['labels'],'bound_row':11,'filter_support':14}
 first,main=c['templates'][-2:];assert c['roots']==['emptyApplicationsGiveArbitraryFilterFixed','emptySupportedArbitraryFilterExistsFixed']
 assert first['output']==i(noapp(bound),i(noapp(row),filt)) and main['output']==i(noapp(bound),ex(row,rowbody))
 for z in (first,main):assert z['parameters']==[G] and z['guards']==[]
 assert first['disequalities']==[]
 expected={(3,x) for x in (1,2,5,6,7,8,9,10,11,100)}|{(14,x) for x in (1,2,3,5,6,7,8,9,10,11,100)}|{(1,2),(1,5),(2,5),(0,5),(7,5),(7,1),(7,2),(7,6),(6,5),(6,1),(6,2)}
 assert len(expected)==32
 actual={frozenset((ts[a][1],ts[b][1])) for a,b in main['disequalities']}
 assert len(main['disequalities'])==32 and actual=={frozenset(x) for x in expected}
 assert all(ts[a][0]==ts[b][0]=='NUM' and ts[a][1]!=ts[b][1] for a,b in main['disequalities'])
 calls=[rr for rr in main['proof'] if rr['rule']=='CALL']
 for name,args,form in [('asDomainNonempty',[d,support,w],ex(support,D(support))),('asDomainEmptyAxiom',[d,row,p,w],ex(row,ad(D(row),empty)))]:
  found=[rr for rr in calls if rr['args'][0]==name];assert len(found)==1 and found[0]['args'][1]==args and found[0]['formula']==form
 assert any(rr['args'][0]=='emptyRowHasSupportedWellFixedSupport14' for rr in calls)
 maps=[rr['args'][1] for rr in calls if rr['args'][0]=='conditionalExistentialMapWithVacuity'];S=ad(D(row),empty);HH=ad(noapp(bound),S)
 assert [support,HH,D(support),supportbody] in maps and [row,noapp(bound),S,rowbody] in maps
 for form in (i(HH,q(support,HH)),i(noapp(bound),q(row,noapp(bound)))):assert any(rr['formula']==form for rr in main['proof'])
 # Track a hypothetical single free label of the opaque G, without unfolding it.
 def free(j,glabel):
  t=ts[j]
  if t[0]=='VAR':assert j==G;return {glabel}
  if t[0]=='NUM':assert t[1]==1;return set()
  if t[0]=='I':return free(t[1],glabel)|free(t[2],glabel)
  if t[0]=='Q':assert ts[t[1]][0]=='NUM';return free(t[2],glabel)-{ts[t[1]][1]}
  assert t[0]=='R' and ts[t[1]][0]==ts[t[2]][0]=='NUM';return {ts[t[1]][1],ts[t[2]][1]}
 for label in (0,1,2,3,5,6,7,8,9,10,11,14,20,100):
  assert free(first['output'],label)==({1,3,11}|({label}-{6,7}))
  assert free(main['output'],label)==({1,11}|({label}-{3,14,6,7}))
 return {'guard_counts':[0,32],'actual_suppliers':{'asDomainNonempty':[1,14,2],'asDomainEmptyAxiom':[1,3,5,2]},'captured_G_labels_in_main':[3,6,7,14],'opaque_G_capture_probes':14,'new_GEN_rows':sum(rr['rule']=='GEN' for sc in (first,main) for rr in sc['proof'])}

imp=import_audit(C);semantic=meanings(C);done,sizes,depths,counts=ns['replay'](C)
negative=[]
for j in range(32):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][j]
 try:ns['replay'](b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('guard_'+str(j))
 else:raise AssertionError(('accepted missing guard',j))
for mode in ('drop_empty','wrong_D_source','wrong_empty_source','missing_source','wrong_map_binder','wrong_G','wrong_well','HYP','bad_GEN'):
 b=copy.deepcopy(C);ss=b['templates'][-1];ix={tuple(t):j for j,t in enumerate(b['terms'])}
 if mode=='drop_empty':ss['output']=b['terms'][ss['output']][2]
 elif mode in ('wrong_D_source','wrong_empty_source','missing_source'):
  name='asDomainNonempty' if mode=='wrong_D_source' else 'asDomainEmptyAxiom';rr=next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]==name)
  if mode=='missing_source':rr['rule']='HYP'
  else:rr['args'][1][1]=ix['NUM',4]
 elif mode=='wrong_map_binder':next(rr for rr in ss['proof'] if rr['rule']=='CALL' and rr['args'][0]=='conditionalExistentialMapWithVacuity')['args'][1][0]=ix['NUM',6]
 elif mode=='wrong_G':b['definitions']['FilterMatrixParameter']=ix['NUM',1]
 elif mode=='wrong_well':b['definitions']['WitnessWell']=b['definitions']['Well_rc']
 elif mode=='HYP':ss['proof'][0]['rule']='HYP'
 else:next(rr for rr in ss['proof'] if rr['rule']=='GEN')['args'][0]=ix['NUM',100]
 try:meanings(b);ns['replay'](b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_ARBITRARY_FILTER_WITNESS_PASS','certificate_sha256':CP,'parent_sha256':PP,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'imports':imp,'semantics':semantic,'templates':len(done),'terms':len(C['terms']),'roots':{n:{'rows':len(done[n]['proof']),'tree_nodes':sizes[n],'tree_depth':depths[n]} for n in C['roots']},'all_rule_counts':dict(counts),'negative_controls':negative,'scope':'Actual supported empty-filter witness for arbitrary native formula parameter G, with exact possibly capturing endpoint. No Gamma11/P0/P/U/D/J closure or kernel theorem.'}
out=H/'native-empty-supported-filter-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
