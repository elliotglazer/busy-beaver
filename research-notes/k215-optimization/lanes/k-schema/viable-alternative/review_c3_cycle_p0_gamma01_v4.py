"""Independent fixed C3 Gamma0/1 source, typed reconstruction and native-link review."""
from pathlib import Path
from functools import lru_cache
from collections import Counter,defaultdict
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys
assert sys.argv[1:] in ([],["--source-only"])
SOURCE_ONLY=bool(sys.argv[1:])
H=Path(__file__).resolve().parent;W=H.parents[2];Q=W/'lanes/q-machine/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='a6f885c3163be4fa46abe32d5b8676c96b0950fb15164f3bb0de2ad5e0748187';PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';AP='c7c6d53bded9484ab0ae9fbe4643bf8812906551eaba60790662ddb55d467953'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(Q/'native-c3-cycle-p0-gamma01-linked-certificate.json',CP);B=load(M/'native-r-only-library-q218.json',PP);X=load(H/'x0-full-definition-block-v1.json',XP);A=load(Q/'native-c3-cycle-p-outer-certificate.json',AP)
SPECS={
'outer0':(E/'native-c2-gamma0-outer-alpha-certificate.json','e5e0045fbab70e715dec771cb6f9c11e5865ee695d8cae7d46d1e56c7b5e0330'),
'filter0':(E/'native-c2-gamma0-filter-core-certificate.json','83ffb03c6cda12a5d2b651518a6fb2c3b9ea0ddd176e22db99012baa5c60264d'),
'outer1':(E/'native-c2-gamma1-outer-alpha-certificate.json','023df11ce54038204a2ffabd8ffabf712e31cfbc7305429224f24a0a59baf555'),
'filter1':(E/'native-c2-gamma1-filter-core-v2-certificate.json','355de96ca0ff6cabd5b9704e964948f2e59894e04ac508f3d8b59b0bfe31c753'),
'well_param':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
'well_output':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),
'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
NAMES={k:'lanes/q-machine/viable-alternative/native-c3-cycle-gamma01-'+k+'-certificate.json'for k in SPECS if k!='ops'};NAMES['ops']=str(SPECS['ops'][0].relative_to(W)).replace('\\','/')
assert C['parent_paths']==NAMES and set(C['parent_pins'])==set(SPECS)
oldlibs={k:load(*p)for k,p in SPECS.items()};newlibs={k:load(W/NAMES[k],C['parent_pins'][k])for k in NAMES}
LP=['fb09b3ea22f6d8a8e8b73d6bbead08884bf5acba3b10b64e29b0ca1cbb293993','a7f33bed4da7795c6462c7f8688c7ef69f54fe99806949ec736615b19592d874'];oldlinks=[load(E/('native-c2-gamma'+str(g)+'-linked-certificate.json'),LP[g])for g in(0,1)]
# Only the source parser class is reused from our independent Gamma4 reader.
source_reader=H/'review_c3_cycle_p0_gamma4.py';assert hashlib.sha256(source_reader.read_bytes()).hexdigest()=='1348ea3f67bc9d010f64f50f75555a95aeb19575f798ed0f39dec4eec697b965'
ops_env={};exec(compile(ast.Module(body=[s for s in ast.parse(source_reader.read_text()).body if isinstance(s,ast.ClassDef)and s.name=='Ops'],type_ignores=[]),str(source_reader),'exec'),ops_env);Ops=ops_env['Ops'];xo=Ops(X);ao=Ops(A)
j=X['roots']['X0Inverse_X17']
for n,cnt in((19,0),(20,4),(21,0),(22,3)):
 _,_,j=xo.allD(j,n)
 for _ in range(cnt):_,j=xo.im(j)
bij,out=xo.im(j);assert(bij,out)==(13761,14002)
_,j=xo.ex(out,23);_,j=xo.both(j);_,j=xo.ex(j,24);_,j=xo.both(j);_,j=xo.both(j);p,_=xo.both(j);assert p==5042
_,_,j=xo.allD(p,25);_,_,j=xo.allD(j,26);_,j=xo.im(j);_,p0=xo.im(j);assert p0==5036
_,_,j=ao.allD(A['definitions']['OuterAlignedOldP24_25'],25);_,_,j=ao.allD(j,26);_,j=ao.im(j);_,oldp0=ao.im(j);assert oldp0==9148==A['definitions']['CommonCaptureSafeP0']
def clauses(op,j):
 a=[]
 for _ in range(10):v,j=op.both(j);a.append(v)
 return a+[j]
oldcl=clauses(ao,oldp0);newcl=clauses(xo,p0);assert oldcl[:2]==[8755,8786]and newcl[:2]==[4089,4121]
def gamma(op,j,g,labels,probe):
 par,_,j=op.allD(j,labels[0]);support,_,j=op.allD(j,labels[1]);well,j=op.im(j);op.well(well,par,support,probe)
 row,j=op.exD(j);sup,j=op.exD(j);assert(row,sup)==labels[2:4];owell,fil=op.both(j);op.well(owell,row,sup,probe)
 x,_,j=op.allD(fil,labels[4]);y,_,j=op.allD(j,labels[5]);left,right=op.iff(j);src,cond=op.both(right)
 op.app(left,row,x,y,probe);op.app(src,25,x,y,probe);op.app(op.neg(cond)if g else cond,par,x,y,probe)
 assert len({1,25,par,support,row,sup,x,y})==8
 return {'parameter':[par,support],'witness':[row,sup],'members':[x,y],'Well_parameter':well,'Well_output':owell,'Filter':fil,'output_App':left,'source_App':src,'parameter_predicate':cond,'negated_parameter':bool(g)}
source_shapes=[{'old':gamma(ao,oldcl[g],g,(12,21,23,24,6,7),100),'canonical':gamma(xo,newcl[g],g,(27,28,29,30,31,32),4096)}for g in(0,1)]
cycle=lambda n:n+1 if 22<=n<64 else(22 if n==64 else n);assert {cycle(n)for n in range(22,65)}==set(range(22,65))
MODES={'I':('F','F'),'Q':('L','F'),'R':('L','L'),'E':('L','L')};RULES={'H1':('L','F'),'H2':('L','L','F'),'H3':('L','L','L'),'H4':('L','L','L'),'H5':('L','L'),'H6':('L','F','F'),'SYM':('L','L')}
roles_cache={}
def roles(c,s):
 key=(id(c),s['name'])
 if key in roles_cache:return roles_cache[key]
 t=c['terms'];seen=set();found=defaultdict(set)
 def walk(j,k):
  if(j,k)in seen:return
  seen.add((j,k));a=t[j]
  if a[0]=='VAR':found[j].add(k);return
  if a[0]=='NUM':assert k=='L'or a[1]==1;return
  assert k=='F';ka,kb=MODES[a[0]];walk(a[1],ka);walk(a[2],kb)
 walk(s['output'],'F');assert set(found)==set(s['parameters'])and all(len(v)==1 for v in found.values())
 r=tuple(next(iter(found[p]))for p in s['parameters']);roles_cache[key]=r;return r
def transformer(o,n):
 tt=n['terms'];lookup={tuple(t):i for i,t in enumerate(tt)};assert len(lookup)==len(tt)<50000;ot=o['terms'];seen=defaultdict(set)
 @lru_cache(None)
 def tr(j,k):
  a=ot[j];seen[j].add(k)
  if a[0]=='VAR':return lookup[tuple(a)]
  if a[0]=='NUM':assert type(a[1])is int and(k=='L'or a[1]==1);return lookup['NUM',cycle(a[1])if k=='L'else 1]
  assert k=='F';ka,kb=MODES[a[0]];return lookup[a[0],tr(a[1],ka),tr(a[2],kb)]
 return tr,seen
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP;bd=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 bd.append(st)
e={'__file__':str(reader)};exec(compile(ast.Module(body=bd,type_ignores=[]),str(reader),'exec'),e);replay=e['ns']['replay']
def parent_check(key,c,native=True):
 assert time.monotonic()-START<25;o=oldlibs[key];assert o['templates'][:95]==B['templates']and o['terms'][:len(B['terms'])]==B['terms']
 if key=='ops':assert c==o;stat={'unchanged':True}
 else:
  assert c['generic_q218_parent_sha256']==PP and c['original_certificate_sha256']==SPECS[key][1]and c['label_cycle']==[22,64,22]
  assert c['source_pin']==o['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  assert c['templates'][:95]==B['templates']and c['terms'][:len(B['terms'])]==B['terms']and len(c['templates'])==len(o['templates'])and c['roots']==o['roots']
  tr,vis=transformer(o,c);schemas={s['name']:s for s in o['templates']};counts=Counter();ng=0
  for os,ns in zip(o['templates'][95:],c['templates'][95:]):
   assert not os['guards'];expect=copy.deepcopy(os);expect['output']=tr(os['output'],'F');expect['parameters']=[tr(j,k)for j,k in zip(os['parameters'],roles(o,os))];expect['disequalities']=[[tr(j,'L')for j in pair]for pair in os['disequalities']];ng+=len(os['disequalities'])
   for rr,ro in zip(expect['proof'],os['proof']):
    rule=ro['rule'];a=ro['args'];counts[rule]+=1;rr['formula']=tr(ro['formula'],'F')
    if rule=='MP':rr['args']=copy.deepcopy(a)
    elif rule=='GEN':rr['args']=[tr(a[0],'L'),a[1]]
    elif rule=='CALL':
     rs=roles(o,schemas[a[0]]);assert len(a[1])==len(rs);rr['args']=[a[0],[tr(j,k)for j,k in zip(a[1],rs)],copy.deepcopy(a[2])]
    else:assert rule in RULES and len(a)==len(RULES[rule]);rr['args']=[tr(j,k)for j,k in zip(a,RULES[rule])]
   assert ns==expect
  stat={'templates':len(c['templates']),'rows_reconstructed':sum(counts.values()),'disequalities_reconstructed':ng,'rule_counts':dict(counts),'formal_parameter_roles_checked':True,'typed_term_positions':sum(len(s)for s in vis.values())}
 if native and not SOURCE_ONLY:
  done,sz,dp,cnt=replay(c);assert not cnt.get('CODE_ALIAS_R00',0)
 else:done={t['name']:t for t in c['templates']} if SOURCE_ONLY else {}
 stat['native_replayed']=bool(native and not SOURCE_ONLY)
 return done,stat
verified={};stats={}
for key,c in newlibs.items():verified[key],stats[key]=parent_check(key,c)
# Independently audit the two shared concrete Well endpoints against the complete clauses.
wp=newlibs['well_param'];wo=newlibs['well_output'];wpo=Ops(wp);woo=Ops(wo)
wl,wr=wpo.im(wp['templates'][-1]['output']);wpo.well(wl,27,28,4096);wpo.well(wr,27,28,100)
ol,orr=woo.im(wo['templates'][-1]['output']);woo.well(ol,29,30,100);woo.well(orr,29,30,4096)
# Fresh independent shared term pool; only actual verified native exports may enter links.
pool=[];idx={}
def put(t):
 if t not in idx:assert len(pool)<50000;idx[t]=len(pool);pool.append(t)
 return idx[t]
def imp(a,b):return put(('I',a,b))
def ci(c,j,binding=None):
 binding=binding or{}
 @lru_cache(None)
 def go(i):
  if i in binding:return binding[i]
  t=c['terms'][i]
  if t[0]=='NUM':return put(tuple(t))
  assert t[0]in MODES;return put((t[0],go(t[1]),go(t[2])))
 return go(j)
@lru_cache(None)
def free(j):
 t=pool[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]in('R','E'):return frozenset(pool[x][1]for x in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 assert t[0]=='Q';return free(t[2])-{pool[t[1]][1]}
assert ci(wp,wl)==ci(X,source_shapes[0]['canonical']['Well_parameter'])and ci(wo,orr)==ci(X,source_shapes[0]['canonical']['Well_output'])
def packet_header(c):
 assert c['parent_paths']==NAMES and c['parent_pins']==C['parent_pins']and c['original_link_pins']==LP
 assert c['source_X0_sha256']==XP and c['paid_outer_sha256']==AP and(c['canonical_P'],c['canonical_P0'],c['old_common_P0'])==(5042,5036,9148)
 assert len(c['clauses'])==2
packet_header(C)
def link_check(c,g,compare=True):
 assert c['conjunct_index']==g and c['original_link_sha256']==LP[g]and c['endpoint']==89 and len(c['proof'])==90
 if compare:
  o=oldlinks[g];tr,_=transformer(o,c);alias={k:(k+str(g)if k in('outer','filter')else k)for k in o['parent_pins']}
  for k,pin in o['parent_pins'].items():assert pin==SPECS[alias[k]][1]
  assert c['definitions']=={k:tr(j,'F')for k,j in o['definitions'].items()}and c['output']==tr(o['output'],'F')
  for ro,rn in zip(o['proof'],c['proof']):
   rr=copy.deepcopy(ro);rr['formula']=tr(ro['formula'],'F');a=ro['args']
   if ro['rule']=='CALL':
    key=alias[ro['parent']];s=next(s for s in oldlibs[key]['templates']if s['name']==ro['export']);rs=roles(oldlibs[key],s);assert len(a)==len(rs);rr['parent']=key;rr['args']=[tr(j,k)for j,k in zip(a,rs)]
   elif ro['rule']=='GEN':rr['args']=[tr(a[0],'L'),a[1]]
   else:assert ro['rule']=='MP'
   assert rn==rr
 old=ci(A,oldcl[g]);new=ci(X,newcl[g]);assert ci(c,c['definitions']['OldAlignedGamma'+str(g)])==old and ci(c,c['definitions']['ActualGamma'+str(g)])==new
 assert ci(c,c['output'])==imp(old,new)and free(old)==free(new)=={1,25}
 rows=[];guards=0
 for i,r in enumerate(c['proof']):
  f=ci(c,r['formula']);a=r['args'];rule=r['rule']
  if rule=='CALL':
   key=r['parent'];s=verified[key][r['export']];assert not s['guards']and len(s['parameters'])==len(a);bind=dict(zip(s['parameters'],[ci(c,j)for j in a]))
   for x,y in s['disequalities']:
    x,y=pool[ci(newlibs[key],x,bind)],pool[ci(newlibs[key],y,bind)];assert x[0]==y[0]=='NUM'and x[1]!=y[1];guards+=1
   assert f==ci(newlibs[key],s['output'],bind)
  elif rule=='MP':
   x,y=a;assert 0<=x<i and 0<=y<i;t=pool[rows[x]];assert t==('I',rows[y],f)
  elif rule=='GEN':
   x,y=a;assert 0<=y<i;n=ci(c,x);assert pool[n][0]=='NUM'and pool[n][1]>0;assert pool[f]==('Q',n,rows[y])
  else:raise AssertionError(('unproved import',rule))
  rows.append(f)
 assert rows[89]==ci(c,c['output']);return {'rules':dict(Counter(r['rule']for r in c['proof'])),'instantiated_disequalities':guards,'source':oldcl[g],'target':newcl[g]}
linkstats=[link_check(c,g)for g,c in enumerate(C['clauses'])];negative=[]
def badlink(g,name,edit):
 b=copy.deepcopy(C['clauses'][g]);edit(b)
 try:link_check(b,g,False)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('accepted link corruption',name))
for g in(0,1):
 badlink(g,'wrong conjunct '+str(g),lambda c,g=g:c.__setitem__('conjunct_index',1-g))
 badlink(g,'bare target '+str(g),lambda c,g=g:c.__setitem__('output',c['definitions']['ActualGamma'+str(g)]))
 badlink(g,'wrong whole-P0 source '+str(g),lambda c,g=g:c['definitions'].__setitem__('OldAlignedGamma'+str(g),c['definitions']['ActualGamma'+str(g)]))
 badlink(g,'receipt as proof '+str(g),lambda c:c['proof'][0].__setitem__('export','review_pass'))
 badlink(g,'open HYP '+str(g),lambda c:c['proof'][0].__setitem__('rule','HYP'))
 def bm(c):i,r=next((i,r)for i,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=i
 badlink(g,'forward MP '+str(g),bm)
 def bg(c):r=next(r for r in c['proof']if r['rule']=='GEN');r['args'][0]=c['terms'].index(['NUM',25])
 badlink(g,'wrong GEN '+str(g),bg)
 def bc(c):r=next(r for r in c['proof']if r['rule']=='CALL'and r['args']);r['args'][0]=c['terms'].index(['NUM',1])
 badlink(g,'wrong instantiated CALL '+str(g),bc)
def badparent(key,name,edit,native=False):
 b=copy.deepcopy(newlibs[key]);edit(b)
 try:replay(b)if native and not SOURCE_ONLY else parent_check(key,b,False)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('accepted parent corruption',name))
badparent('domains','domain formal parameter altered',lambda c:next(s for s in c['templates'][95:]if len(s['parameters'])>1)['parameters'].reverse())
for key in('filter0','filter1','well_param','well_output'):badparent(key,'missing native guard '+key,lambda c:c['templates'][-1]['disequalities'].pop(),True)
def h1bad(c):
 r=next(r for s in c['templates'][95:]for r in s['proof']if r['rule']=='H1');assert r['args'][0]!=r['args'][1];r['args'][1]=r['args'][0]
# The outer0 probe schemas contain actual direct H1 rows; domains has none.
badparent('outer0','H1 formula argument treated as a numeric label',h1bad,True)
for name,g,wrong in [('Gamma0 changed to exclusion',0,1),('Gamma1 negation omitted',1,0)]:
 try:gamma(xo,newcl[g],wrong,(27,28,29,30,31,32),4096)
 except AssertionError:negative.append(name)
 else:raise AssertionError(name)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_AND_CONSUMPTION_CHECK_PASS_NATIVE_REPLAY_PENDING' if SOURCE_ONLY else 'INDEPENDENT_C3_CYCLE_GAMMA01_PASS','source_only':SOURCE_ONLY,'native_libraries_replayed':0 if SOURCE_ONLY else len(verified),'negative_validation_mode':'typed source comparison and link-rule checks only' if SOURCE_ONLY else 'actual native replays plus source and link checks','certificate_sha256':CP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'native_reader_sha256':RP,'source_X0_sha256':XP,'paid_outer_sha256':AP,'native_parent_pins':C['parent_pins'],'reconstructed_parent_audits':stats,'complete_source_shapes':source_shapes,'link_audits':linkstats,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':('Exact source statements, typed reconstruction and declared-parent consumption checked; actual parent native replay remains pending. No final proof verdict.' if SOURCE_ONLY else 'Exact full Gamma0_8755->4089 and Gamma1_8786->4121 with eight actual native parent replays.')+' Includes source/typed-role audit of shared Well/domain suppliers. No whole P0/P/U/C3 or kernel claim.'}
p=H/('c3-cycle-p0-gamma01-static-check.json' if SOURCE_ONLY else 'c3-cycle-p0-gamma01-independent-check.json');assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
