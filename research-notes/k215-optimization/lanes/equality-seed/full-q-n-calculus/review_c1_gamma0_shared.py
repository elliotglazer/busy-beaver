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
'outer':(S/'native-c1-gamma0-outer-certificate.json','20f8e61a675fcea1c9d012a18666c42c8f0374a9cb3824c3b567b1442345d08d'),
'app':(S/'native-c1-gamma0-app-certificate.json','c578f14bb45918671b36453a7ad3e1dc82dfa1b80375d502dc9376ae0480c541'),
'well_param':(S/'native-c1-gamma0-well_param-certificate.json','6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff'),
'well_output':(S/'native-c1-gamma0-well_output-certificate.json','9d2190756f894105f5baa874c2d26050c7c8a7f65cecc487290bac35bf8c0bd8'),
'filter':(S/'native-c1-gamma0-filter-certificate.json','d0a5757846a8d8fc78c3eaca8e6ab5cf61fa03bea856c7c15c1f294f6e8ddac1'),
'domains':(QD/'native-domain-probe-schema-certificate.json',QP),
'ops':(H/'native-gamma0-congruence-operations-certificate.json',CP)}
cs={}
for alias,(path,pin) in spec.items():
 raw=path.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;cs[alias]=json.loads(raw)
LP='5533182adc3cf5d62d2df595a684cb9ae71565f81991185fab248bfa6218aa59';link=load('native-c1-gamma0-linked-certificate.json',LP)
# Exact source clause0 is selected from the actual whole P0, not its metadata.
a,b=old[0],new[0];assert a==imo(8764) and b==ims(6141)
assert substitute(im1(6617),17,29)[0]==a and fv(a)==fv(b)=={1,29}
def fields(j,roles):
 ar,asu,tr,tsu,x,y=roles;da,j=allD(j,ar);dsa,j=allD(j,asu);wa,j=arrow(j)
 dt,j=exD(j,tr);dst,j=exD(j,tsu);wt,fil=both(j);dx,j=allD(fil,x);dy,mat=allD(j,y)
 fw,bw=both(mat);at,rhs=arrow(fw);assert arrow(bw)==(rhs,at);arapp,aa=both(rhs)
 return dict(WellA=wa,WellT=wt,Filter=fil,Matrix=mat,AppT=at,AppR=arapp,AppA=aa,domains=(da,dsa,dt,dst,dx,dy))
fo=fields(a,(20,12,27,28,6,7));fn=fields(b,(31,32,33,34,35,36))
# Endpoint specification only. The independently replayed outer parent pays it.
changed=[]
@lru_cache(None)
def outer_spec(j):
 z=T[j]
 if z[0] in ('NUM','R'):return j
 if z[0]=='I':return I(outer_spec(z[1]),outer_spec(z[2]))
 v=T[z[1]][1];body=z[2];v2={20:31,12:32,27:33,28:34}.get(v,v)
 if v2!=v:
  assert v2 not in fv(body)-{v};changed.append((v,v2));body,ev=substitute(body,v,v2);assert not ev
 return Q(v2,outer_spec(body))
mid=outer_spec(a);assert changed==[(20,31),(12,32),(27,33),(28,34)]
fm=fields(mid,(31,32,33,34,6,7))
def dold(v):return Q(2,I(R(1,2),R(v,2)))
partial=Q(35,I(dold(35),Q(36,I(dold(36),fn['Matrix']))))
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
expected={'outer':(a,mid),'well_param':(fn['WellA'],fm['WellA']),'well_output':(fm['WellT'],fn['WellT']),'filter':(fm['Filter'],partial)}
for al,(u,v) in expected.items():
 c=cs[al];par=cs['app'] if al=='filter' else base;pn=99 if al=='filter' else 97
 assert len(c['templates'])==pn+1 and c['templates'][:pn]==par['templates'] and c['terms'][:len(par['terms'])]==par['terms']
 assert c['parent_certificate_sha256']==(spec['app'][1] if al=='filter' else PINS['base']) and c['source_clause_pair']==[8764,6141]
 assert imp(c,c['definitions']['Input'])==u and imp(c,c['definitions']['Output'])==v
 s=c['templates'][-1];assert not s['parameters'] and not s['guards'] and imp(c,s['output'])==I(u,v)
 for x,y in s['disequalities']:
  l,r=c['terms'][x],c['terms'][y];assert l[0]==r[0]=='NUM' and l[1]!=r[1]
# Independently reconstruct the all-row App statements and exact capture guards.
app=cs['app'];assert len(app['templates'])==99 and app['templates'][:97]==base['templates'] and app['terms'][:len(base['terms'])]==base['terms']
row_id=app['templates'][97]['parameters'][0];assert app['terms'][row_id]==['VAR','c1Gamma0App','row'];rho=node('VAR','independent','row')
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
oldapp=substitute(substitute(fm['AppT'],6,35)[0],7,36)[0]
gold,oldctx=symbolic_row(oldapp,33);gnew,newctx=symbolic_row(fn['AppT'],33)
assert oldctx=={5} and newctx=={37}
for s,u,v in zip(app['templates'][97:99],(gold,gnew),(gnew,gold)):
 assert s['parameters']==[row_id] and not s['guards'] and imp(app,s['output'],{row_id:rho})==I(u,v)
 variable=[];fixed=[]
 for x,y in s['disequalities']:
  if row_id in (x,y):z=y if x==row_id else x;assert app['terms'][z][0]=='NUM';variable.append(app['terms'][z][1])
  else:l,r=app['terms'][x],app['terms'][y];assert l[0]==r[0]=='NUM' and l[1]!=r[1];fixed.append((x,y))
 assert sorted(variable)==[5,37] and len(fixed)==74
for row,key in ((29,'AppR'),(31,'AppA'),(33,'AppT')):
 oa=substitute(substitute(fm[key],6,35)[0],7,36)[0];na=fn[key];info=app['instances'][str(row)]
 assert imp(app,info['old'])==oa and imp(app,info['actual'])==na
 assert fv(oa)==fv(na)=={1,row,35,36}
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
# The filter's six App uses are actual checked CALL rows, both directions.
uses=[]
for r in cs['filter']['templates'][-1]['proof']:
 if r['rule']=='CALL' and r['args'][0] in app['roots']:
  assert len(r['args'][1])==1 and r['args'][2]==[];z=cs['filter']['terms'][r['args'][1][0]];assert z[0]=='NUM';uses.append((r['args'][0],z[1]))
assert sorted(uses)==sorted((n,r) for n in app['roots'] for r in (29,31,33))
# Independent linked CALL/MP/GEN reader. Every CALL imports a finite proof.
scs={al:{s['name']:s for s in c['templates']} for al,c in cs.items()}
def native(al,name,args):
 s=scs[al][name];assert len(args)==len(s['parameters']) and not s['guards'];bd=dict(zip(s['parameters'],args))
 for x,y in s['disequalities']:
  l,r=T[imp(cs[al],x,bd)],T[imp(cs[al],y,bd)];assert l[0]==r[0]=='NUM' and l[1]!=r[1]
 return imp(cs[al],s['output'],bd)
defs={'OldAlignedGamma0':a,'OuterRenamedGamma0':mid,'ActualGamma0':b,'OldAlignedFilter':fm['Filter'],'CanonicalAppsOldDomains':partial,'ActualFilter':fn['Filter']}
linkpins={al:p for al,(_,p) in spec.items() if al!='app'}
def check_link(c):
 assert c['parent_pins']==linkpins and c['source_terms']=={'aligned_P0':9149,'old_gamma0':8764,'actual_P0':7073,'actual_gamma0':6141}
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
 for value in (5,37):
  def drop(c,idx=idx,value=value):
   s=c['templates'][idx];j=next(j for j,(x,y) in enumerate(s['disequalities']) if row_id in (x,y) and any(c['terms'][v]==['NUM',value] for v in (x,y)));s['disequalities'].pop(j)
  corrupt_native('app',str(idx)+' missing row guard '+str(value),drop)
 corrupt_native('app',str(idx)+' undeclared parameter',lambda c,idx=idx:c['templates'][idx].__setitem__('parameters',[]))
 corrupt_native('app',str(idx)+' SUBST',lambda c,idx=idx:c['templates'][idx]['proof'][0].__setitem__('rule','SUBST'))
for al in ('outer','filter','well_param','well_output'):
 corrupt_native(al,'missing first guard',lambda c:c['templates'][-1]['disequalities'].pop(0))
 corrupt_native(al,'missing last guard',lambda c:c['templates'][-1]['disequalities'].pop())
 corrupt_native(al,'unknown ALPHA',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','ALPHA'))
def switch_app(c):
 r=next(r for r in c['templates'][-1]['proof'] if r['rule']=='CALL' and r['args'][0]==app['roots'][0]);r['args'][0]=app['roots'][1]
corrupt_native('filter','wrong App direction',switch_app)
# Add tiny one-row closed consumers; guarded all-row soundness rests on the
# preceding symbolic replay, not these finite diagnostics.
valid=[]
for value in (0,1,8,35,36,100,4096,5,37):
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
  f=instantiate(s['output']);c['templates'].append({'name':s['name']+'IndependentAt'+str(value),'parameters':[],'guards':[],'disequalities':[[instantiate(x),instantiate(y)] for x,y in s['disequalities']],'output':f,'proof':[{'rule':'CALL','args':[s['name'],[term('NUM',value)],[]],'formula':f}],'endpoint':0})
 if value in (5,37):
  try:replay(c)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('forbidden native App CALL '+str(value))
  else:raise AssertionError('forbidden native CALL accepted')
 else:done,_,_,_=replay(c);assert len(done)==101;valid.append(value)
def bad_link(label,edit):
 c=copy.deepcopy(link);edit(c)
 try:check_link(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('link: '+label)
 else:raise AssertionError('accepted link '+label)
bad_link('wrong source clause',lambda c:c['source_terms'].__setitem__('old_gamma0',8795))
bad_link('wrong target clause',lambda c:c['source_terms'].__setitem__('actual_gamma0',6173))
bad_link('wrong dependency hash',lambda c:c['parent_pins'].__setitem__('filter','0'*64))
bad_link('invented primitive',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
bad_link('wrong root',lambda c:c.__setitem__('output',c['definitions']['ActualGamma0']))
mi=next(i for i,r in enumerate(link['proof']) if r['rule']=='MP');gi=next(i for i,r in enumerate(link['proof']) if r['rule']=='GEN')
bad_link('MP self reference',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
bad_link('GEN future reference',lambda c:c['proof'][gi]['args'].__setitem__(1,len(c['proof'])))
for al in ('outer','filter','well_param','well_output','domains'):
 j=next(i for i,r in enumerate(link['proof']) if r.get('parent')==al)
 bad_link(al+' wrong formula',lambda c,j=j:c['proof'][j].__setitem__('formula',c['definitions']['ActualGamma0']))
assert time.monotonic()-START<25
report={'status':'INDEPENDENT_C1_GAMMA0_AND_SHARED_CHILDREN_PASS','utc':datetime.now(timezone.utc).isoformat(),'linked_sha256':LP,'native_pins':{a:p for a,(_,p) in spec.items()},'native_templates_replayed':native_counts,'linked_rows':len(link['proof']),'closed_GEN_rows':sum(r['rule']=='GEN' for r in link['proof']),'source_clause':[8764,6141],'source_P0':[9149,7073],'old_roles':[20,12,27,28,6,7],'canonical_roles':[31,32,33,34,35,36],'symbolic_App_guards':[5,37],'fixed_true_App_guards_per_schema':74,'row_capture_binders':{'old':[5],'actual':[37]},'extra_native_App_instances':valid,'filter_App_uses':uses,'negative_controls':negative,'seconds':time.monotonic()-START,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'All five new native children and exact90-row C1 Gamma0 link accepted conventionally. Uniform App schemas for any natural row except5,37 at exact fixed layouts. No unproved C2 relabeling, fullP0/P/U/X0, numeral-bound or kernel claim.'}
p=H/'c1-gamma0-shared-independent-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
