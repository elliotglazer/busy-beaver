"""Independent exact C1 Gamma10 new alpha proofs and finite link review."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[1]
prior=W/'lanes/k214-lean/check-forward-pt-gamma4-independent.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='c300c1501edd900b3fb4a9a0f18ba9bc87f2b83f46834229135fcc7a7408f77b'
exec(compile(prior.read_text().split('\nA=nthconj(whole,4)')[0],str(prior)+'[whole PT intake only]','exec'),globals())
ROOT=W;S=K;QD=H;H=W/'lanes/equality-seed/full-q-n-calculus'
intake=T;T=ts;node=mk;arrow=im;allD=ad;labels=labs
exD=lambda j,x:both(ex(j,x))
LP='e52ff0ac7eb105f88f08a18affafb098b85300167f698c63da57120bfc97c8c2';NP9='60bae8b4e0009734b6ff0bdd3265dcdecf3cf8b816ab40783168630f03a63a83'
assert hashlib.sha256((S/'native-u-output-pt-gamma9-proof.txt').read_bytes()).hexdigest()==NP9
link=load(S/'native-u-output-pt-gamma9-linked-certificate.json',LP)
spec={
'outer':(S/'native-u-output-pt-gamma9-outer-certificate.json','3203ffe731d155e4e0140ac6ab1762df9b1a5b0a87475a4496c3eb1325aed698'),
'filter':(S/'native-u-output-pt-gamma9-filter-certificate.json','f17b637f399d381350855773ed61a7be596804ffc853155583b15cc2e64ac8a8'),
'well_paramA':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),
'well_paramB':(M/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),
'well_output':(QD/'native-u-output-pt-gamma2-well-certificate.json','de0947cb5ab81d4a80014bcbaebaccaab4ac4e3d6be2a558d7b65689c7d2eb73'),
'domains':(QD/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'apps':(QD/'native-u-output-pt-gamma2-app-certificate.json','93b738d3d5cc04769ef52204ba2ebe2cf43068989dc55e5eecba688620b5916e'),
'diagonal':(QD/'native-u-output-pt-gamma8-diagonal-certificate.json','3ce55ae99e458357f62f10680dc4d0c8ac00daf678026dc9c288248121bb64b2'),
'edge':(S/'native-u-output-pt-gamma9-inner-edge-app-certificate.json','a235949db1991e504c5082389b674a4fa638c51b28f24f0b94e7963a6a82eb58'),
'ops':(H/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
cs={}
for key,(p,h)in spec.items():
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==h;cs[key]=json.loads(raw)
a,b=nthconj(whole,9),nthconj(ap0,9)
assert a==safe(import_(O,7244),17,28)and b==import_(X,13072)and fv(a)==fv(b)=={1,28}
assert import_(intake,intake['roots']['old_common_P0'])==whole
assert import_(intake,intake['clauses'][9]['old_common_conjunct'])==a and import_(intake,intake['clauses'][9]['actual_conjunct'])==b
assert intake['clauses'][9]['old_common_conjunct']==2181 and intake['roots']['old_common_P0']==3196
assert intake['whole_capture_events']==[[17,28,28,101]]and intake['clauses'][9]['capture_events']==[]
def fields(j,rs):
 ar,asu,br,bsu,tr,tsu,x,y,z=rs
 da,j=allD(j,ar);dsa,j=allD(j,asu);wa,j=arrow(j)
 db,j=allD(j,br);dsb,j=allD(j,bsu);wb,j=arrow(j)
 dt,j=exD(j,tr);dst,j=exD(j,tsu);wt,fil=both(j)
 dx,j=allD(fil,x);dy,mat=allD(j,y);fw,bw=both(mat);at,rhs=arrow(fw);assert arrow(bw)==(rhs,at)
 rr,rest=both(rhs);nb,inner=both(rest);dz,pair=exD(inner,z);ea,eb=both(pair)
 return dict(WellA=wa,WellB=wb,WellT=wt,Filter=fil,Matrix=mat,AppT=at,AppR=rr,Nb=nb,Inner=inner,EdgeA=ea,EdgeB=eb,domains=[da,dsa,db,dsb,dt,dst,dx,dy,dz])
fo=fields(a,(12,21,3,14,22,23,6,7,30));fn=fields(b,(30,31,32,33,34,35,36,37,38))
def nb(x,y,z):return And(Q(z,Iff(R(x,z),R(y,z))),Q(z,Iff(R(z,x),R(z,y))))
assert fo['Nb']==nb(6,7,100)and fn['Nb']==nb(36,37,4096)
assert fo['EdgeA']==App(12,30,30)and fo['EdgeB']==App(3,6,30)
assert fn['EdgeA']==happ(30,38,38,20)and fn['EdgeB']==happ(32,36,38,20)
assert fv(fo['EdgeA'])=={1,12,30}and fv(fo['EdgeB'])=={1,3,6,30}
assert fv(fn['EdgeA'])=={1,30,38}and fv(fn['EdgeB'])=={1,32,36,38}
initial_capture=list(captures);captures.clear()
def rename_bound(j,m):
 changes={}
 @lru_cache(None)
 def go(k):
  z=T[k]
  if z[0]in('NUM','R'):return k
  if z[0]=='I':return I(go(z[1]),go(z[2]))
  assert z[0]=='Q';x=T[z[1]][1];y=m.get(x,x);body=z[2]
  if x!=y:
   assert y not in fv(body)-{x};changes[x]=changes.get(x,0)+1;body=safe(body,x,y)
  return Q(y,go(body))
 result=go(j);assert fv(result)==fv(j);return result,changes
mid,changes=rename_bound(a,{12:30,21:31,3:32,14:33,22:34,23:35})
assert changes=={12:1,21:1,3:1,14:1,22:1,23:1}and captures==[[12,30,30,101]]
local_capture=list(captures);fm=fields(mid,(30,31,32,33,34,35,6,7,101))
assert fm['EdgeA']==App(30,101,101)and fm['EdgeB']==App(32,6,101)
partial,moves=rename_bound(fm['Filter'],{6:36,7:37,101:38});assert moves=={6:1,7:1,101:1}and captures==local_capture
@lru_cache(None)
def replacefil(j):
 if j==fm['Filter']:return partial
 z=T[j]
 if z[0]in('NUM','R'):return j
 if z[0]=='I':return I(replacefil(z[1]),replacefil(z[2]))
 return Q(T[z[1]][1],replacefil(z[2]))
mm=replacefil(mid);ff=fields(mm,(30,31,32,33,34,35,36,37,38))
assert ff['Filter']==partial and fv(partial)==fv(fm['Filter'])=={1,28,30,32,34}
for key,r,s,d in [('WellA',30,31,13),('WellB',32,33,15),('WellT',34,35,17)]:
 assert ff[key]==fm[key]==Well(r,s)and fn[key]==hw(r,s,d)and{6,7}<=labels(ff[key])
assert ff['EdgeA']==App(30,38,38)and ff['EdgeB']==App(32,36,38)
def dold(v):return Q(2,I(R(1,2),R(v,2)))
def dnew(v):return Q(v+1,I(R(1,v+1),R(v,v+1)))
assert fo['domains']==[dold(v)for v in(12,21,3,14,22,23,6,7,30)]
assert ff['domains']==[dold(v)for v in range(30,39)]and fn['domains']==[dnew(v)for v in range(30,39)]
# Import symbolic native terms only with an explicitly declared binding.
def imp(c,j,bd=None):
 bd=bd or {};cache={}
 def go(i):
  if i in bd:return bd[i]
  if i in cache:return cache[i]
  z=c['terms'][i]
  if z[0]in('NUM','VAR'):r=node(*z)
  else:assert z[0]in('I','R','E','Q')and all(0<=t<i for t in z[1:]);r=node(z[0],go(z[1]),go(z[2]))
  cache[i]=r;return r
 return go(j)
for key,u,v,rows,guards in [('outer',a,mid,16874,185),('filter',fm['Filter'],partial,8200,73)]:
 c=cs[key];assert c['parent_certificate_sha256']==PP and c['source_clause_pair']==[2181,13072]and c['paid_outer_U_sha256']==UP and c['intake_sha256']==IP
 assert len(c['templates'])==98 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 assert imp(c,c['definitions']['Input'])==u and imp(c,c['definitions']['Output'])==v
 sc=c['templates'][-1];assert not sc['parameters']and not sc['guards']and imp(c,sc['output'])==I(u,v)
 assert len(sc['proof'])==rows and len(sc['disequalities'])==guards
 for x,y in sc['disequalities']:assert c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]
for key,u,v in [('well_paramA',fn['WellA'],ff['WellA']),('well_paramB',fn['WellB'],ff['WellB']),('well_output',ff['WellT'],fn['WellT'])]:
 sc=cs[key]['templates'][-1];assert not sc['parameters']and not sc['guards']and imp(cs[key],sc['output'])==I(u,v)
# Actual source occurrences only: both inner App arguments are x,z.
for key,instances,forbidden in [('apps',[(28,'AppR'),(34,'AppT')],[5,38]),('diagonal',[(30,'EdgeA')],[5,39]),('edge',[(32,'EdgeB')],[5,39])]:
 c=cs[key];assert len(c['templates'])==99 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 rowid=c['templates'][97]['parameters'][0]
 for sc in c['templates'][97:]:
  assert sc['parameters']==[rowid]and not sc['guards'];var=[]
  for x,y in sc['disequalities']:
   if rowid in(x,y):z=y if x==rowid else x;assert c['terms'][z][0]=='NUM';var.append(c['terms'][z][1])
   else:assert c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]
  assert sorted(var)==forbidden and len(sc['disequalities'])==76
 for row,field in instances:
  for sc,goal in zip(c['templates'][97:],(I(ff[field],fn[field]),I(fn[field],ff[field]))):assert imp(c,sc['output'],{rowid:N(row)})==goal
assert fv(ff['EdgeA'])=={1,30,38}and fv(ff['EdgeB'])=={1,32,36,38}
assert ff['EdgeA']!=ff['EdgeB']
edge=cs['edge'];erow=edge['templates'][97]['parameters'][0];rho=node('VAR','independent','row')
def abstract(j,row):
 contexts=[]
 @lru_cache(None)
 def go(i,env=()):
  z=T[i]
  if z[0]=='NUM':assert i==F;return i
  if z[0]=='I':return I(go(z[1],env),go(z[2],env))
  if z[0]=='Q':return Q(T[z[1]][1],go(z[2],(T[z[1]][1],)+env))
  assert z[0]=='R';vs=[]
  for v in z[1:]:
   if T[v][1]==row and row not in env:contexts.append(env);vs.append(rho)
   else:vs.append(v)
  return node('R',*vs)
 result=go(j);assert contexts;return result,{x for env in contexts for x in env}
gold,oc=abstract(ff['EdgeB'],32);gnew,nc=abstract(fn['EdgeB'],32);assert oc=={5}and nc=={39}
for sc,goal in zip(edge['templates'][97:],(I(gold,gnew),I(gnew,gold))):assert imp(edge,sc['output'],{erow:rho})==goal
assert imp(edge,edge['instances']['32']['old'])==ff['EdgeB']and imp(edge,edge['instances']['32']['actual'])==fn['EdgeB']
reader=H/'review_native_r00_erasure.py';RP='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay'];counts={};schemas={}
for key,c in cs.items():
 assert time.monotonic()-START<25 and c['source_pin']==P['source_pin']
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for sc in c['templates']for r in sc['proof'])
 done,_,_,_=replay(c);schemas[key]=done;counts[key]=len(done)
extra={'composition','distribution','neighborhoodProbe100To4096','neighborhoodProbe4096To100'}
def native(key,name,args):
 assert name in set(cs[key]['roots'])|(extra if key=='ops'else set());sc=schemas[key][name]
 assert len(args)==len(sc['parameters'])and not sc['guards'];bd=dict(zip(sc['parameters'],args))
 for x,y in sc['disequalities']:
  x,y=T[imp(cs[key],x,bd)],T[imp(cs[key],y,bd)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return imp(cs[key],sc['output'],bd)
assert native('ops','neighborhoodProbe100To4096',[N(36),N(37)])==I(ff['Nb'],fn['Nb'])
assert native('ops','neighborhoodProbe4096To100',[N(36),N(37)])==I(fn['Nb'],ff['Nb'])
def check_link(c):
 assert c['parent_pins']=={k:pin for k,(_,pin)in spec.items()}
 assert c['source_terms']=={'intake_common_P0':3196,'intake_old_gamma9':2181,'raw_old_gamma9':7244,'actual_P0':13158,'actual_gamma9':13072}
 assert c['paid_outer_U_sha256']==UP and c['intake_sha256']==IP and c['full_x0_sha256']==XP and c['whole_witness_sha256']==OP
 seen=set()
 for j,t in enumerate(c['terms']):
  assert tuple(t)not in seen;seen.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0
  else:assert len(t)==3 and t[0]in('I','R','E','Q')and all(type(x)is int and 0<=x<j for x in t[1:])
 assert{k:imp(c,v)for k,v in c['definitions'].items()}=={'OldAlignedGamma9':a,'OuterRenamedGamma9':mid,'ActualGamma9':b,'OldAlignedFilter':fm['Filter'],'CanonicalAppsOldDomains':partial,'ActualFilter':fn['Filter']}
 out=[];calls=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   args=[imp(c,x)for x in r['args']];f=native(r['parent'],r['export'],args);calls.append((r['parent'],r['export'],args))
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;z=T[out[p]];assert z[0]=='I'and z[1]==out[q];f=z[2]
  else:
   assert r['rule']=='GEN';x,p=r['args'];assert type(p)is int and 0<=p<j;x=imp(c,x);assert T[x][0]=='NUM';f=node('Q',x,out[p]);gens.append(T[x][1])
  assert f==imp(c,r['formula']);out.append(f)
 assert len(out)==224 and c['endpoint']==223 and out[-1]==imp(c,c['output'])==I(a,b)
 return calls,gens
calls,gens=check_link(link);assert sorted(gens)==list(range(30,39))+[38]
assert sorted((n,T[args[0]][1])for key,n,args in calls if key=='apps')==sorted((n,r)for n in cs['apps']['roots']for r in(28,34))
assert sorted((n,T[args[0]][1])for key,n,args in calls if key=='edge')==sorted((n,r)for n in cs['edge']['roots']for r in(32,))
ds=[(n,T[args[0]][1],T[args[1]][1])for key,n,args in calls if key=='domains']
expected=[('domainFreshToProbe2',v,v+1)for v in(30,31,32,33,36,37,38)]+[('domainProbe2ToFresh',v,v+1)for v in(34,35,38)]
assert sorted(ds)==sorted(expected)
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted',label))
for key in('outer','filter'):
 for mode in('guard0','guardlast','SUBST','selfMP','GENfuture'):
  c=copy.deepcopy(cs[key]);sc=c['templates'][-1]
  if mode=='guard0':sc['disequalities'].pop(0)
  elif mode=='guardlast':sc['disequalities'].pop()
  elif mode=='SUBST':sc['proof'][0]['rule']='SUBST'
  elif mode=='selfMP':i,r=next((i,r)for i,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=i
  else:next(r for r in sc['proof']if r['rule']=='GEN')['args'][1]=len(sc['proof'])
  reject(c,key+'_'+mode,replay)
for mode in('wrong_pin','wrong_source','wrong_target','SUBST','MPself','GENfuture','GENbinder','wrongWell','wrongApp','wrongEdge','reverseEdge','App38','Edge5','Edge39','dropEndpoint'):
 c=copy.deepcopy(link)
 def num(n):
  i=next((i for i,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if i is None:i=len(c['terms']);c['terms'].append(['NUM',n])
  return i
 if mode=='wrong_pin':c['parent_pins']['filter']='0'*64
 elif mode=='wrong_source':c['source_terms']['raw_old_gamma9']=7200
 elif mode=='wrong_target':c['source_terms']['actual_gamma9']=13032
 elif mode=='SUBST':c['proof'][0]['rule']='SUBST'
 elif mode=='MPself':i,r=next((i,r)for i,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=i
 elif mode=='GENfuture':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=224
 elif mode=='GENbinder':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=num(29)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_paramA')['parent']='well_output'
 elif mode=='reverseEdge':
  r=next(r for r in c['proof']if r.get('parent')=='edge');r['export']=next(n for n in cs['edge']['roots']if n!=r['export'])
 elif mode=='dropEndpoint':c['output']=c['definitions']['ActualGamma9']
 else:
  key='apps'if mode in('wrongApp','App38')else'edge';n={'wrongApp':31,'wrongEdge':35,'App38':38,'Edge5':5,'Edge39':39}[mode]
  next(r for r in c['proof']if r.get('parent')==key)['args'][0]=num(n)
 reject(c,'link_'+mode,check_link)
for si in(97,98):
 for value in(5,39):
  c=copy.deepcopy(edge);sc=c['templates'][si];j=next(j for j,(x,y)in enumerate(sc['disequalities'])if erow in(x,y)and any(c['terms'][z]==['NUM',value]for z in(x,y)));sc['disequalities'].pop(j)
  reject(c,'edge'+str(si)+'_missing_guard'+str(value),replay)
 c=copy.deepcopy(edge);c['templates'][si]['parameters']=[];reject(c,'edge'+str(si)+'_undeclared_parameter',replay)
assert time.monotonic()-START<25
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'FORWARD_PT_GAMMA9_NEW_SUPPLIERS_LINK_PASS_DIAGONAL_REVIEW_PENDING','certificate_sha256':LP,'note_sha256':NP9,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'parent_pins':{k:h for k,(_,h)in spec.items()},'parent_templates_replayed':counts,'source':[13164,13158,13072],'raw_old_clause':7244,'whole_substitution':[17,28],'initial_capture':initial_capture,'local_outer_capture':local_capture,'outer_changes':changes,'filter_changes':moves,'edge_symbolic_members':[36,38],'edge_symbolic_exclusions':[5,39],'closed_GEN_binders':gens,'linked_rows':224,'domain_uses':ds,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact forward PTGamma9 and new outer/filter/x,z edge. Shared diagonal actual30 use and finite proof checked; its separate uniform source review belongs to K. No wholePT/U or kernel claim.'}
p=OWN/'forward-pt-gamma9-independent-check.json';assert not p.exists();p.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,indent=2));print(hashlib.sha256(p.read_bytes()).hexdigest())
