from pathlib import Path
import ast,copy,json,hashlib,time
from functools import lru_cache
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative';QD=ROOT/'lanes/q-machine/viable-alternative'
# Reuse only this reviewer's prior independent source parser, stopping before
# any proof replay or output. No producer generator/checker is executed.
source_review=H/'review_c1_common_p0_gamma4.py';assert hashlib.sha256(source_review.read_bytes()).hexdigest()=='69050a397b99bd716fdfb623d2e8f05ea1a9e3f32641968740c9a0a79811b782'
exec(compile(source_review.read_text(encoding='utf-8-sig').split('# Independent eleven-clause map')[0],str(source_review),'exec'),globals())
START=time.monotonic();QP='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089';CP='6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'
spec={
'outer':(S/'native-c1-gamma2-outer-certificate.json','0bcd6235b4ea2dcf4c9f8e4b467fd7e152bb8cecab059397ffa81b049c12493c'),
'app':(S/'native-c1-gamma2-app-certificate.json','a110cd1b355b244b546782b538c73897b923fa9c81852de72cb57d49fcb25268'),
'well_paramA':(S/'native-c1-gamma0-well_param-certificate.json','6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff'),
'well_paramB':(S/'native-c1-gamma2-well_param-certificate.json','5eaadfc9353c025cc7c557a46f2da6c9dbd754f2a4d324f3a6a008d6e19f6215'),
'well_output':(S/'native-c1-gamma2-well_output-certificate.json','3c32b29cd589f8e6063d5f6adf090b004bd45e517279db2e645ec9859aada9a6'),
'filter':(S/'native-c1-gamma2-filter-certificate.json','e35175fb041bc6688cf7cdecf7d7294ce16759388696d6c3807f3feac0160ed7'),
'domains':(QD/'native-domain-probe-schema-certificate.json',QP),
'ops':(H/'native-gamma0-congruence-operations-certificate.json',CP)}
cs={}
for alias,(path,pin) in spec.items():
 raw=path.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;cs[alias]=json.loads(raw)
LP='2e2456180ef345898caa5dfbebb43a02534e0bcfe5c261035588e2941e6cbbd4';link=load('native-c1-gamma2-linked-certificate.json',LP)
# Recover index2 from the actual whole witness and canonical C1 wrappers.
a,b=old[2],new[2];assert a==imo(8831) and b==ims(6431)
original=split(im1(7385))[2]
assert substitute(original,17,29)==(a,[]) and fv(a)==fv(b)=={1,29}
def fields(j,roles):
 ar,asu,br,bsu,tr,tsu,x,y=roles
 da,j=allD(j,ar);dsa,j=allD(j,asu);wa,j=arrow(j)
 db,j=allD(j,br);dsb,j=allD(j,bsu);wb,j=arrow(j)
 dt,j=exD(j,tr);dst,j=exD(j,tsu);wt,fil=both(j);dx,j=allD(fil,x);dy,mat=allD(j,y)
 fw,bw=both(mat);at,rhs=arrow(fw);assert arrow(bw)==(rhs,at)
 rr,union=both(rhs);na,rb=arrow(union);ra,f=arrow(na);assert f==F
 return dict(WellA=wa,WellB=wb,WellT=wt,Filter=fil,Matrix=mat,AppT=at,AppR=rr,AppA=ra,AppB=rb,domains=(da,dsa,db,dsb,dt,dst,dx,dy))
fo=fields(a,(20,12,22,31,27,28,6,7));fn=fields(b,(31,32,33,34,35,36,37,38))
# Lexical binding specification only. The native outer proof below must pay it.
mapping={20:31,12:32,22:33,31:34,27:35,28:36};changed={}
@lru_cache(None)
def outer_spec(j,env=()):
 z=T[j];env=dict(env)
 if z[0]=='NUM':assert j==F;return j
 if z[0]=='R':return R(*(env.get(T[v][1],T[v][1]) for v in z[1:]))
 if z[0]=='I':return I(outer_spec(z[1],tuple(sorted(env.items()))),outer_spec(z[2],tuple(sorted(env.items()))))
 assert z[0]=='Q';v=T[z[1]][1];v2=mapping.get(v,v)
 if v!=v2:changed[v]=changed.get(v,0)+1
 env[v]=v2;return Q(v2,outer_spec(z[2],tuple(sorted(env.items()))))
mid=outer_spec(a);assert changed=={20:1,12:1,22:1,31:1,27:1,28:1}
assert fv(mid)=={1,29} and binding(mid)==binding(a)
assert T[a][:2]==('Q',N(20))
_,first_capture=substitute(T[a][2],20,31);assert first_capture==[(31,101,20,31)]
fm=fields(mid,(31,32,33,34,35,36,6,7))
def dold(v):return Q(2,I(R(1,2),R(v,2)))
def dnew(v):return Q(v+1,I(R(1,v+1),R(v,v+1)))
assert fo['domains']==tuple(dold(v) for v in (20,12,22,31,27,28,6,7))
assert fm['domains']==tuple(dold(v) for v in (31,32,33,34,35,36,6,7))
assert fn['domains']==tuple(dnew(v) for v in range(31,39))
partial=Q(37,I(dold(37),Q(38,I(dold(38),fn['Matrix']))))
# Canonical import also handles declared symbolic label parameters in proofs.
def imp(c,j,bd=None):
 bd=bd or {};cache={}
 def go(i):
  if i in bd:return bd[i]
  if i in cache:return cache[i]
  z=c['terms'][i]
  if z[0] in ('NUM','VAR'):r=node(*z)
  else:assert z[0] in ('I','R','E','Q');r=node(z[0],go(z[1]),go(z[2]))
  cache[i]=r;return r
 return go(j)
expected={'outer':(a,mid),'well_paramA':(fn['WellA'],fm['WellA']),'well_paramB':(fn['WellB'],fm['WellB']),'well_output':(fm['WellT'],fn['WellT']),'filter':(fm['Filter'],partial)}
for al,(u,v) in expected.items():
 c=cs[al];par=cs['app'] if al=='filter' else base;pn=99 if al=='filter' else 97
 assert len(c['templates'])==pn+1 and c['templates'][:pn]==par['templates'] and c['terms'][:len(par['terms'])]==par['terms']
 assert c['parent_certificate_sha256']==(spec['app'][1] if al=='filter' else PINS['base']) 
 if al!='well_paramA':assert c['source_clause_pair']==[8831,6431]
 assert imp(c,c['definitions']['Input'])==u and imp(c,c['definitions']['Output'])==v
 s=c['templates'][-1];assert not s['parameters'] and not s['guards'] and imp(c,s['output'])==I(u,v)
 for x,y in s['disequalities']:
  l,r=c['terms'][x],c['terms'][y];assert l[0]==r[0]=='NUM' and l[1]!=r[1]
# Independently reconstruct the all-row App statements and exact capture guards.
app=cs['app'];assert len(app['templates'])==99 and app['templates'][:97]==base['templates'] and app['terms'][:len(base['terms'])]==base['terms']
row_id=app['templates'][97]['parameters'][0];assert app['terms'][row_id]==['VAR','c1Gamma2App','row'];rho=node('VAR','independent','row')
def symbolic_row(j,value):
 contexts=[]
 @lru_cache(None)
 def go(k,env=()):
  z=T[k]
  if z[0]=='NUM':assert k==F;return k
  if z[0]=='I':return I(go(z[1],env),go(z[2],env))
  if z[0]=='Q':return Q(T[z[1]][1],go(z[2],(T[z[1]][1],)+env))
  assert z[0]=='R';args=[]
  for v in z[1:]:
   n=T[v][1]
   if n==value and value not in env:contexts.append(env);args.append(rho)
   else:args.append(v)
  return node('R',*args)
 result=go(j);assert contexts;return result,{n for e in contexts for n in e}
oldapp=substitute(substitute(fm['AppT'],6,37)[0],7,38)[0]
gold,oldctx=symbolic_row(oldapp,35);gnew,newctx=symbolic_row(fn['AppT'],35)
assert oldctx=={5} and newctx=={39}
for s,u,v in zip(app['templates'][97:99],(gold,gnew),(gnew,gold)):
 assert s['parameters']==[row_id] and not s['guards'] and imp(app,s['output'],{row_id:rho})==I(u,v)
 variable=[];fixed=[]
 for x,y in s['disequalities']:
  if row_id in (x,y):z=y if x==row_id else x;assert app['terms'][z][0]=='NUM';variable.append(app['terms'][z][1])
  else:l,r=app['terms'][x],app['terms'][y];assert l[0]==r[0]=='NUM' and l[1]!=r[1];fixed.append((x,y))
 assert sorted(variable)==[5,39] and len(fixed)==74
for row,key in ((29,'AppR'),(31,'AppA'),(33,'AppB'),(35,'AppT')):
 oa=substitute(substitute(fm[key],6,37)[0],7,38)[0];na=fn[key];info=app['instances'][str(row)]
 assert imp(app,info['old'])==oa and imp(app,info['actual'])==na
 assert fv(oa)==fv(na)=={1,row,37,38}
 for s,ex in zip(app['templates'][97:99],(I(oa,na),I(na,oa))):assert imp(app,s['output'],{row_id:N(row)})==ex
# Reader is distinct from the producer checker; all native parents replay.
reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35';body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
native_counts={}
for al,c in cs.items():
 assert not any(r['rule'] in ('HYP','SUBST','ALPHA','CODE_ALIAS_R00') for s in c['templates'] for r in s['proof'])
 done,_,_,_=replay(c);native_counts[al]=len(done)
# The filter's eight App uses are actual checked CALL rows, both directions.
uses=[]
for r in cs['filter']['templates'][-1]['proof']:
 if r['rule']=='CALL' and r['args'][0] in app['roots']:
  assert len(r['args'][1])==1 and r['args'][2]==[];z=cs['filter']['terms'][r['args'][1][0]];assert z[0]=='NUM';uses.append((r['args'][0],z[1]))
assert sorted(uses)==sorted((n,r) for n in app['roots'] for r in (29,31,33,35))
# Independent linked CALL/MP/GEN reader. Every CALL imports a finite proof.
scs={al:{s['name']:s for s in c['templates']} for al,c in cs.items()}
def native(al,name,args):
 assert name in set(cs[al]['roots'])|({'composition','distribution'} if al=='ops' else set())
 s=scs[al][name];assert len(args)==len(s['parameters']) and not s['guards'];bd=dict(zip(s['parameters'],args))
 for x,y in s['disequalities']:
  l,r=T[imp(cs[al],x,bd)],T[imp(cs[al],y,bd)];assert l[0]==r[0]=='NUM' and l[1]!=r[1]
 return imp(cs[al],s['output'],bd)
defs={'OldAlignedGamma2':a,'OuterRenamedGamma2':mid,'ActualGamma2':b,'OldAlignedFilter':fm['Filter'],'CanonicalAppsOldDomains':partial,'ActualFilter':fn['Filter']}
linkpins={al:p for al,(_,p) in spec.items() if al!='app'}
def check_link(c):
 assert c['parent_pins']==linkpins and c['source_terms']=={'aligned_P0':9149,'old_gamma2':8831,'actual_P0':7073,'actual_gamma2':6431}
 assert c['aligned_whole_p_sha256']==PINS['outer'] and c['full_x0_sha256']==PINS['source'] and c['whole_witness_sha256']==PINS['w1']
 for k,v in defs.items():assert imp(c,c['definitions'][k])==v
 done=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=native(r['parent'],r['export'],[imp(c,z) for z in r['args']])
  elif r['rule']=='MP':
   p,q=r['args'];assert 0<=p<j and 0<=q<j;z=T[done[p]];assert z[0]=='I' and z[1]==done[q];f=z[2]
  else:
   assert r['rule']=='GEN';x,p=r['args'];assert 0<=p<j;x=imp(c,x);assert T[x][0]=='NUM';f=node('Q',x,done[p])
  assert f==imp(c,r['formula']);done.append(f)
 assert c['endpoint']==len(done)-1 and done[-1]==imp(c,c['output'])==I(a,b)
check_link(link)
negative=[]
def corrupt_native(al,label,edit):
 c=copy.deepcopy(cs[al]);edit(c)
 try:replay(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(al+': '+label)
 else:raise AssertionError('accepted '+al+label)
for idx in (97,98):
 for value in (5,39):
  def drop(c,idx=idx,value=value):
   s=c['templates'][idx];j=next(j for j,(x,y) in enumerate(s['disequalities']) if row_id in (x,y) and any(c['terms'][v]==['NUM',value] for v in (x,y)));s['disequalities'].pop(j)
  corrupt_native('app',str(idx)+' missing row guard '+str(value),drop)
 corrupt_native('app',str(idx)+' undeclared parameter',lambda c,idx=idx:c['templates'][idx].__setitem__('parameters',[]))
 corrupt_native('app',str(idx)+' SUBST',lambda c,idx=idx:c['templates'][idx]['proof'][0].__setitem__('rule','SUBST'))
for al in ('outer','filter','well_paramA','well_paramB','well_output'):
 corrupt_native(al,'missing first guard',lambda c:c['templates'][-1]['disequalities'].pop(0))
 corrupt_native(al,'missing last guard',lambda c:c['templates'][-1]['disequalities'].pop())
 corrupt_native(al,'unknown ALPHA',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','ALPHA'))
def switch_app(c):
 r=next(r for r in c['templates'][-1]['proof'] if r['rule']=='CALL' and r['args'][0]==app['roots'][0]);r['args'][0]=app['roots'][1]
corrupt_native('filter','wrong App direction',switch_app)
# Add tiny one-row closed consumers; guarded all-row soundness rests on the
# preceding symbolic replay, not these finite diagnostics.
valid=[]
for value in (0,1,8,37,38,100,4096,5,39):
 c=copy.deepcopy(app);ts=c['terms'];ix={tuple(z):j for j,z in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def instantiate(j):
  if j==row_id:return term('NUM',value)
  z=ts[j]
  if z[0] in ('NUM','VAR'):return j
  return term(z[0],instantiate(z[1]),instantiate(z[2]))
 for s in app['templates'][97:99]:
  f=instantiate(s['output']);c['templates'].append({'name':s['name']+'IndependentAt'+str(value),'parameters':[],'guards':[],'disequalities':[[instantiate(x),instantiate(y)] for x,y in s['disequalities'] if instantiate(x)!=instantiate(y)],'output':f,'proof':[{'rule':'CALL','args':[s['name'],[term('NUM',value)],[]],'formula':f}],'endpoint':0})
 if value in (5,39):
  try:replay(c)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('forbidden native App CALL '+str(value))
  else:raise AssertionError('forbidden native CALL accepted')
 else:done,_,_,_=replay(c);assert len(done)==101;valid.append(value)
def bad_link(label,edit):
 c=copy.deepcopy(link);edit(c)
 try:check_link(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('link: '+label)
 else:raise AssertionError('accepted link '+label)
bad_link('wrong source clause',lambda c:c['source_terms'].__setitem__('old_gamma2',8795))
bad_link('wrong target clause',lambda c:c['source_terms'].__setitem__('actual_gamma2',6173))
bad_link('wrong dependency hash',lambda c:c['parent_pins'].__setitem__('filter','0'*64))
bad_link('invented primitive',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
bad_link('wrong root',lambda c:c.__setitem__('output',c['definitions']['ActualGamma2']))
mi=next(i for i,r in enumerate(link['proof']) if r['rule']=='MP');gi=next(i for i,r in enumerate(link['proof']) if r['rule']=='GEN')
bad_link('MP self reference',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
bad_link('GEN future reference',lambda c:c['proof'][gi]['args'].__setitem__(1,len(c['proof'])))
for al in ('outer','filter','well_paramA','well_paramB','well_output','domains'):
 j=next(i for i,r in enumerate(link['proof']) if r.get('parent')==al)
 bad_link(al+' wrong formula',lambda c,j=j:c['proof'][j].__setitem__('formula',c['definitions']['ActualGamma2']))
assert time.monotonic()-START<25
assert sorted(T[imp(link,r['args'][0])][1] for r in link['proof'] if r['rule']=='GEN')==list(range(31,39))
domain_uses=[(r['export'],*[T[imp(link,z)][1] for z in r['args']]) for r in link['proof'] if r.get('parent')=='domains']
assert domain_uses==[('domainFreshToProbe2',v,v+1) for v in (31,32,33,34)]+[('domainProbe2ToFresh',v,v+1) for v in (35,36)]+[('domainFreshToProbe2',v,v+1) for v in (37,38)]
report={'status':'INDEPENDENT_C1_GAMMA2_AND_SHARED_CHILDREN_PASS','utc':datetime.now(timezone.utc).isoformat(),'linked_sha256':LP,'native_pins':{a:p for a,(_,p) in spec.items()},'native_templates_replayed':native_counts,'linked_rows':len(link['proof']),'closed_GEN_rows':sum(r['rule']=='GEN' for r in link['proof']),'source_clause':[8831,6431],'source_P0':[9149,7073],'old_roles':[20,12,22,31,27,28,6,7],'canonical_roles':[31,32,33,34,35,36,37,38],'first_alpha_capture':first_capture,'symbolic_App_guards':[5,39],'fixed_true_App_guards_per_schema':74,'row_capture_binders':{'old':[5],'actual':[39]},'extra_native_App_instances':valid,'filter_App_uses':uses,'domain_uses':domain_uses,'negative_controls':negative,'seconds':time.monotonic()-START,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact C1 Gamma2 clause8831->6431 and source binding of all new native children. App schemas uniform for row other than5,39 at fixed members37/38. Each Well direction remains exact. No fullP0/P/U/X0, literal Q machine, bound or kernel claim.'}
p=ROOT/'lanes/pra-lean/c1-gamma2-independent-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2))
