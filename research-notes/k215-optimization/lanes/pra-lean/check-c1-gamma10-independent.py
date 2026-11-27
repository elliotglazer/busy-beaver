"""Independent exact C1 Gamma10 new alpha proofs and finite link review."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
ROOT=Path(__file__).resolve().parents[2];OWN=Path(__file__).resolve().parent
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative';M=ROOT/'lanes/logical-basis/bb195-metatheory';QD=ROOT/'lanes/q-machine/viable-alternative'
r=H/'review_c1_common_p0_gamma4.py';assert hashlib.sha256(r.read_bytes()).hexdigest()=='69050a397b99bd716fdfb623d2e8f05ea1a9e3f32641968740c9a0a79811b782'
exec(compile(r.read_text().split('# Independent eleven-clause map')[0],str(r)+'[independent whole-source intake]','exec'),globals())
START=time.monotonic();LP='b5b82e286db2b6981291d832c9f3a5a99b8458f5b7c7c99d79ffc4b44cdaeb19';NP='9e65616ac960247d013452e5985724c41e4be6dacc1dd2828aaff3bd518280be'
assert hashlib.sha256((M/'native-c1-gamma10-linked-proof.txt').read_bytes()).hexdigest()==NP
link=load('native-c1-gamma10-linked-certificate.json',LP,M)
spec={
'outer':(M/'native-c1-gamma10-outer-certificate.json','8d03573e7e07e5670369188a403422ca55452cf10c0ea9a4c9ad82c5247eee68'),
'filter':(M/'native-c1-gamma10-filter-certificate.json','43e20972d6ee4ea94e6de4b2a8688dc0be88c007282b9c6aac12cd19065e4af6'),
'well_paramA':(S/'native-c1-gamma0-well_param-certificate.json','6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff'),
'well_paramB':(S/'native-c1-gamma2-well_param-certificate.json','5eaadfc9353c025cc7c557a46f2da6c9dbd754f2a4d324f3a6a008d6e19f6215'),
'well_output':(S/'native-c1-gamma2-well_output-certificate.json','3c32b29cd589f8e6063d5f6adf090b004bd45e517279db2e645ec9859aada9a6'),
'domains':(QD/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'apps':(S/'native-c1-gamma2-app-certificate.json','a110cd1b355b244b546782b538c73897b923fa9c81852de72cb57d49fcb25268'),
'edge':(S/'native-c1-gamma9-inner-edge-app-certificate.json','8a86adce5692d81f3954f7d405f45e1bbf7fa6b2d5ee55481075a679832a0985'),
'ops':(H/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
cs={}
for key,(p,h)in spec.items():
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==h;cs[key]=json.loads(raw)
a,b=old[10],new[10];assert a==imo(9119)and b==ims(7043)
assert substitute(split(im1(7385))[10],17,29)==(a,[])and fv(a)==fv(b)=={1,29}
def fields(j,rs):
 ar,asu,br,bsu,tr,tsu,x,y,z=rs
 da,j=allD(j,ar);dsa,j=allD(j,asu);wa,j=arrow(j)
 db,j=allD(j,br);dsb,j=allD(j,bsu);wb,j=arrow(j)
 dt,j=exD(j,tr);dst,j=exD(j,tsu);wt,fil=both(j)
 dx,j=allD(fil,x);dy,mat=allD(j,y);fw,bw=both(mat);at,rhs=arrow(fw);assert arrow(bw)==(rhs,at)
 rr,rest=both(rhs);nb,inner=both(rest);dz,pair=exD(inner,z);ea,eb=both(pair)
 return dict(WellA=wa,WellB=wb,WellT=wt,Filter=fil,Matrix=mat,AppT=at,AppR=rr,Nb=nb,Inner=inner,EdgeA=ea,EdgeB=eb,domains=[da,dsa,db,dsb,dt,dst,dx,dy,dz])
fo=fields(a,(24,32,26,3,27,28,6,7,30));fn=fields(b,(31,32,33,34,35,36,37,38,39))
def nb(x,y,z):return And(Q(z,Iff(R(x,z),R(y,z))),Q(z,Iff(R(z,x),R(z,y))))
assert fo['Nb']==nb(6,7,100)and fn['Nb']==nb(37,38,4096)
assert fv(fo['EdgeA'])=={1,24,6,30}and fv(fo['EdgeB'])=={1,26,6,30}
assert fv(fn['EdgeA'])=={1,31,37,39}and fv(fn['EdgeB'])=={1,33,37,39}
def rename_bound(j,m):
 changes={}
 @lru_cache(None)
 def go(k,env=()):
  z=T[k];env=dict(env)
  if z[0]=='NUM':assert k==F;return k
  if z[0]=='R':return R(*(env.get(T[v][1],T[v][1])for v in z[1:]))
  if z[0]=='I':return I(go(z[1],tuple(sorted(env.items()))),go(z[2],tuple(sorted(env.items()))))
  assert z[0]=='Q';x=T[z[1]][1];y=m.get(x,x)
  if x!=y:changes[x]=changes.get(x,0)+1
  env[x]=y;return Q(y,go(z[2],tuple(sorted(env.items()))))
 result=go(j);assert binding(j)==binding(result)and fv(j)==fv(result);return result,changes
mid,changes=rename_bound(a,{24:31,26:33,3:34,27:35,28:36});assert changes=={24:1,26:1,3:1,27:1,28:1}
fm=fields(mid,(31,32,33,34,35,36,6,7,30))
partial,moves=rename_bound(fm['Filter'],{6:37,7:38,30:39});assert moves=={6:1,7:1,30:1}
@lru_cache(None)
def replacefil(j):
 if j==fm['Filter']:return partial
 z=T[j]
 if z[0]in('NUM','R'):return j
 if z[0]=='I':return I(replacefil(z[1]),replacefil(z[2]))
 return Q(T[z[1]][1],replacefil(z[2]))
mm=replacefil(mid);ff=fields(mm,(31,32,33,34,35,36,37,38,39))
assert ff['Filter']==partial and fv(partial)==fv(fm['Filter'])=={1,29,31,33,35}
for key in('WellA','WellB','WellT'):assert ff[key]==fm[key]and{6,7}<=labels(ff[key])
def dold(v):return Q(2,I(R(1,2),R(v,2)))
def dnew(v):return Q(v+1,I(R(1,v+1),R(v,v+1)))
assert fo['domains']==[dold(v)for v in(24,32,26,3,27,28,6,7,30)]
assert ff['domains']==[dold(v)for v in range(31,40)]and fn['domains']==[dnew(v)for v in range(31,40)]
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
for key,u,v,rows,guards in [('outer',a,mid,11739,145),('filter',fm['Filter'],partial,7280,73)]:
 c=cs[key];assert c['parent_certificate_sha256']==PINS['base']and c['source_clause_pair']==[9119,7043]and c['aligned_whole_p_sha256']==PINS['outer']
 assert len(c['templates'])==98 and c['templates'][:97]==base['templates']and c['terms'][:len(base['terms'])]==base['terms']
 assert imp(c,c['definitions']['Input'])==u and imp(c,c['definitions']['Output'])==v
 sc=c['templates'][-1];assert not sc['parameters']and not sc['guards']and imp(c,sc['output'])==I(u,v)
 assert len(sc['proof'])==rows and len(sc['disequalities'])==guards
 for x,y in sc['disequalities']:assert c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]
for key,u,v in [('well_paramA',fn['WellA'],ff['WellA']),('well_paramB',fn['WellB'],ff['WellB']),('well_output',ff['WellT'],fn['WellT'])]:
 sc=cs[key]['templates'][-1];assert not sc['parameters']and not sc['guards']and imp(cs[key],sc['output'])==I(u,v)
# Actual source occurrences only: both inner App arguments are x,z.
for key,instances,forbidden in [('apps',[(29,'AppR'),(35,'AppT')],[5,39]),('edge',[(31,'EdgeA'),(33,'EdgeB')],[5,40])]:
 c=cs[key];assert len(c['templates'])==99 and c['templates'][:97]==base['templates']and c['terms'][:len(base['terms'])]==base['terms']
 rowid=c['templates'][97]['parameters'][0]
 for sc in c['templates'][97:]:
  assert sc['parameters']==[rowid]and not sc['guards'];var=[]
  for x,y in sc['disequalities']:
   if rowid in(x,y):z=y if x==rowid else x;assert c['terms'][z][0]=='NUM';var.append(c['terms'][z][1])
   else:assert c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]
  assert sorted(var)==forbidden and len(sc['disequalities'])==76
 for row,field in instances:
  for sc,goal in zip(c['templates'][97:],(I(ff[field],fn[field]),I(fn[field],ff[field]))):assert imp(c,sc['output'],{rowid:N(row)})==goal
assert fv(ff['EdgeA'])=={1,31,37,39}and fv(ff['EdgeB'])=={1,33,37,39}
assert ff['EdgeA']!=ff['EdgeB']
reader=H/'review_native_r00_erasure.py';RP='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay'];counts={};schemas={}
for key,c in cs.items():
 assert time.monotonic()-START<25 and c['source_pin']==base['source_pin']
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for sc in c['templates']for r in sc['proof'])
 done,_,_,_=replay(c);schemas[key]=done;counts[key]=len(done)
extra={'composition','distribution','neighborhoodProbe100To4096','neighborhoodProbe4096To100'}
def native(key,name,args):
 assert name in set(cs[key]['roots'])|(extra if key=='ops'else set());sc=schemas[key][name]
 assert len(args)==len(sc['parameters'])and not sc['guards'];bd=dict(zip(sc['parameters'],args))
 for x,y in sc['disequalities']:
  x,y=T[imp(cs[key],x,bd)],T[imp(cs[key],y,bd)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return imp(cs[key],sc['output'],bd)
assert native('ops','neighborhoodProbe100To4096',[N(37),N(38)])==I(ff['Nb'],fn['Nb'])
assert native('ops','neighborhoodProbe4096To100',[N(37),N(38)])==I(fn['Nb'],ff['Nb'])
def check_link(c):
 assert c['parent_pins']=={k:pin for k,(_,pin)in spec.items()}
 assert c['source_terms']=={'aligned_P0':9149,'old_gamma10':9119,'actual_P0':7073,'actual_gamma10':7043}
 assert c['aligned_whole_p_sha256']==PINS['outer']and c['full_x0_sha256']==PINS['source']and c['whole_witness_sha256']==PINS['w1']
 seen=set()
 for j,t in enumerate(c['terms']):
  assert tuple(t)not in seen;seen.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0
  else:assert len(t)==3 and t[0]in('I','R','E','Q')and all(type(x)is int and 0<=x<j for x in t[1:])
 assert{k:imp(c,v)for k,v in c['definitions'].items()}=={'OldAlignedGamma10':a,'OuterRenamedGamma10':mid,'ActualGamma10':b,'OldAlignedFilter':fm['Filter'],'CanonicalAppsOldDomains':partial,'ActualFilter':fn['Filter']}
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
calls,gens=check_link(link);assert sorted(gens)==list(range(31,40))+[39]
assert sorted((n,T[args[0]][1])for key,n,args in calls if key=='apps')==sorted((n,r)for n in cs['apps']['roots']for r in(29,35))
assert sorted((n,T[args[0]][1])for key,n,args in calls if key=='edge')==sorted((n,r)for n in cs['edge']['roots']for r in(31,33))
ds=[(n,T[args[0]][1],T[args[1]][1])for key,n,args in calls if key=='domains']
expected=[('domainFreshToProbe2',v,v+1)for v in(31,32,33,34,37,38,39)]+[('domainProbe2ToFresh',v,v+1)for v in(35,36,39)]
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
for mode in('wrong_pin','wrong_source','wrong_target','SUBST','MPself','GENfuture','GENbinder','wrongWell','wrongApp','wrongEdge','reverseEdge','App39','Edge5','Edge40','dropEndpoint'):
 c=copy.deepcopy(link)
 def num(n):
  i=next((i for i,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if i is None:i=len(c['terms']);c['terms'].append(['NUM',n])
  return i
 if mode=='wrong_pin':c['parent_pins']['filter']='0'*64
 elif mode=='wrong_source':c['source_terms']['old_gamma10']=9083
 elif mode=='wrong_target':c['source_terms']['actual_gamma10']=6987
 elif mode=='SUBST':c['proof'][0]['rule']='SUBST'
 elif mode=='MPself':i,r=next((i,r)for i,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=i
 elif mode=='GENfuture':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=224
 elif mode=='GENbinder':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=num(29)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_paramA')['parent']='well_output'
 elif mode=='reverseEdge':
  r=next(r for r in c['proof']if r.get('parent')=='edge');r['export']=next(n for n in cs['edge']['roots']if n!=r['export'])
 elif mode=='dropEndpoint':c['output']=c['definitions']['ActualGamma10']
 else:
  key='apps'if mode in('wrongApp','App39')else'edge';n={'wrongApp':31,'wrongEdge':35,'App39':39,'Edge5':5,'Edge40':40}[mode]
  next(r for r in c['proof']if r.get('parent')==key)['args'][0]=num(n)
 reject(c,'link_'+mode,check_link)
assert time.monotonic()-START<25
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_GAMMA10_NEW_ALPHA_AND_LINK_PASS_SHARED_EDGE_SOURCE_PENDING','certificate_sha256':LP,'note_sha256':NP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'parent_pins':{k:h for k,(_,h)in spec.items()},'parent_templates_replayed':counts,'source_P0':[9149,7073],'source_clause':[9119,7043],'source_scope':'Complete S(C1 witness P0_7385,17,29), clause10','outer_changes':changes,'filter_changes':moves,'old_roles':[24,32,26,3,27,28,6,7,30],'new_roles':[31,32,33,34,35,36,37,38,39],'inner_edges':'Both App(A,x,z) and App(B,x,z); no diagonal or B(z,y)','closed_GEN_binders':gens,'linked_rows':224,'domain_uses':ds,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'New exact outer/filter suppliers and224-row forward9119->7043 link. Actual edge31/33 source consumption and finite proof checked; separate all-row edge source review assigned to K. No wholeP0/P/U/X0 or kernel claim.'}
p=OWN/'c1-gamma10-independent-check.json';assert not p.exists();p.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,indent=2));print(hashlib.sha256(p.read_bytes()).hexdigest())
