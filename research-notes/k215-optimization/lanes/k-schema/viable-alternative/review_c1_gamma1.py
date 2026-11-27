"""Independent source/row audit of C1 Gamma1; no producer code is imported."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,copy,time
H=Path(__file__).resolve().parent;ROOT=H.parents[2];E=ROOT/'lanes/equality-seed/full-q-n-calculus';Q=ROOT/'lanes/q-machine/viable-alternative';START=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin,(str(p),'pin/size');return json.loads(raw)
LP='744cd995f9558aa6cac544171488df9ed17b875561beff804bd66d3792c23e2f';AP='f8484bc415301c92747418cf4e30973dae502028c526b01d77d72e386c7e2ad2';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
link=load(E/'native-c1-gamma1-linked-certificate.json',LP);source=load(H/'x0-full-definition-block-v1.json',XP);aligned=load(H/'native-c1-whole-p-both-outer-certificate.json',OP);witness=load(H/'native-c1-whole-witness-coordinate-certificate.json',WP);prefix=load(H/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')
paths={'outer':E/'native-c1-gamma1-outer-member-certificate.json','app':H/'native-c1-gamma0-app-certificate.json','well_param':H/'native-c1-gamma0-well_param-certificate.json','well_output':H/'native-c1-gamma0-well_output-certificate.json','domains':Q/'native-domain-probe-schema-certificate.json','ops':E/'native-gamma0-congruence-operations-certificate.json'}
pins={'outer':AP,'app':'c578f14bb45918671b36453a7ad3e1dc82dfa1b80375d502dc9376ae0480c541','well_param':'6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff','well_output':'9d2190756f894105f5baa874c2d26050c7c8a7f65cecc487290bac35bf8c0bd8','domains':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'}
cs={k:load(paths[k],p)for k,p in pins.items()};alpha=cs['outer'];assert alpha['templates'][:97]==prefix['templates']and alpha['terms'][:len(prefix['terms'])]==prefix['terms']
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';r={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),r);replay=r['ns']['replay']
for k,c in cs.items():assert time.monotonic()-START<25;replay(c)
DAG=[];indices={}
def t(k,*xs):
 z=(k,*xs)
 if z not in indices:assert len(DAG)<50000;indices[z]=len(DAG);DAG.append(z)
 return indices[z]
def imp(a,b):return t('I',a,b)
F=t('NUM',1)
def imported(c,j,env=None):
 env=env or {};memo={}
 def f(i):
  if i in env:return env[i]
  if i in memo:return memo[i]
  z=c['terms'][i]
  if z[0]=='NUM':a=t(*z)
  else:assert z[0]in('I','Q','R','E');a=t(z[0],f(z[1]),f(z[2]))
  memo[i]=a;return a
 return f(j)
def both(j):
 z=DAG[j];assert z[0]=='I'and z[2]==F;z=DAG[z[1]];assert z[0]=='I';w=DAG[z[2]];assert w[0]=='I'and w[2]==F;return z[1],w[1]
def clauses(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]
def label(j):z=DAG[j];assert z[0]=='NUM';return z[1]
def qbody(j,v):z=DAG[j];assert z[0]=='Q'and label(z[1])==v;return z[2]
def splitimp(j):z=DAG[j];assert z[0]=='I';return z[1:]
def ad(j,v):return splitimp(qbody(j,v))
def ed(j,v):q,f=splitimp(j);assert f==F;b,f=splitimp(qbody(q,v));assert f==F;return both(b)
def fields(j,vs):
 a,ac,b,bc,x,y=vs;da,j=ad(j,a);dac,j=ad(j,ac);wa,j=splitimp(j);db,j=ed(j,b);dbc,j=ed(j,bc);wb,fil=both(j);dx,j=ad(fil,x);dy,mat=ad(j,y);fw,bw=both(mat);ab,rhs=splitimp(fw);assert splitimp(bw)==(rhs,ab);ar,na=both(rhs);aa,f=splitimp(na);assert f==F
 return {'WellParam':wa,'WellOutput':wb,'Filter':fil,'AppOutput':ab,'AppSource':ar,'AppParameter':aa,'domains':(da,dac,db,dbc,dx,dy),'Matrix':mat,'RHS':rhs}
@lru_cache(None)
def fv(j):
 z=DAG[j];k=z[0]
 if k=='NUM':assert z[1]in(0,1);return frozenset()
 if k=='R':return frozenset((label(z[1]),label(z[2])))
 if k=='I':return fv(z[1])|fv(z[2])
 assert k=='Q';return fv(z[2])-{label(z[1])}
@lru_cache(None)
def binds(j):
 z=DAG[j]
 if z[0]in('NUM','R'):return frozenset()
 if z[0]=='I':return binds(z[1])|binds(z[2])
 assert z[0]=='Q';return binds(z[2])|{label(z[1])}
@lru_cache(None)
def subst_free(j,x,y):
 z=DAG[j]
 if z[0]=='NUM':return j
 if z[0]=='R':return t('R',*[t('NUM',y if label(a)==x else label(a))for a in z[1:]])
 if z[0]=='I':return imp(subst_free(z[1],x,y),subst_free(z[2],x,y))
 assert z[0]=='Q';v=label(z[1])
 if v==x or x not in fv(z[2]):return j
 assert v!=y,('capture would require a paid fresh binder',x,y,v)
 return t('Q',z[1],subst_free(z[2],x,y))
old=imported(aligned,8795);actual=imported(source,6173);assert clauses(imported(aligned,9149))[1]==old and clauses(imported(source,7073))[1]==actual
original=clauses(imported(witness,7385))[1];assert subst_free(original,17,29)==old
assert fv(old)==fv(actual)=={1,29};of=fields(old,(20,12,27,28,6,7));nf=fields(actual,(31,32,33,34,35,36))
mapouter={20:31,12:32,27:33,28:34};changes=[]
@lru_cache(None)
def outer(j):
 z=DAG[j]
 if z[0]in('NUM','R'):return j
 if z[0]=='I':return imp(outer(z[1]),outer(z[2]))
 assert z[0]=='Q';v=label(z[1]);w=mapouter.get(v,v);b=z[2]
 if v!=w:
  assert w not in binds(b)and w not in fv(b)-{v};changes.append((v,w));b=subst_free(b,v,w)
 return t('Q',t('NUM',w),outer(b))
mid0=outer(old);assert changes==[(20,31),(12,32),(27,33),(28,34)];mf0=fields(mid0,(31,32,33,34,6,7));fil=mf0['Filter']
x,body=DAG[fil][1:];assert label(x)==6 and 35 not in binds(body)|fv(body);newbody=subst_free(body,6,35);guard,inner=splitimp(newbody);ibody=qbody(inner,7);assert 36 not in binds(ibody)|fv(ibody);newfil=t('Q',t('NUM',35),imp(guard,t('Q',t('NUM',36),subst_free(ibody,7,36))))
@lru_cache(None)
def replacefil(j):
 if j==fil:return newfil
 z=DAG[j]
 if z[0]in('NUM','R'):return j
 return t(z[0],z[1],replacefil(z[2]))if z[0]=='Q'else imp(replacefil(z[1]),replacefil(z[2]))
mid=replacefil(mid0);mf=fields(mid,(31,32,33,34,35,36));assert fv(mid)=={1,29}
expecteddefs={'OriginalOldGamma1':old,'OuterMemberAlignedOldGamma1':mid,'ActualGamma1':actual}
for k in('WellParam','WellOutput','Filter','AppOutput','AppSource','AppParameter'):expecteddefs['Aligned'+k]=mf[k];expecteddefs['Actual'+k]=nf[k]
for k,v in expecteddefs.items():assert imported(alpha,alpha['definitions'][k])==v
aroot=next(s for s in alpha['templates']if s['name']=='c1Gamma1OldToOuterMemberAligned');assert not aroot['parameters']and not aroot['guards']and imported(alpha,aroot['output'])==imp(old,mid)
for a,b in aroot['disequalities']:assert alpha['terms'][a][0]==alpha['terms'][b][0]=='NUM'and alpha['terms'][a][1]!=alpha['terms'][b][1]
schemas={k:{s['name']:s for s in c['templates']}for k,c in cs.items()}
def invoke(alias,name,args):
 s=schemas[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];env=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:assert label(imported(cs[alias],a,env))!=label(imported(cs[alias],b,env))
 return imported(cs[alias],s['output'],env)
# Independently check consumer interfaces; shared proof source acceptance is external.
assert invoke('well_param','c1Gamma0CanonicalWell31_32ToOld',[])==imp(nf['WellParam'],mf['WellParam'])
assert invoke('well_output','c1Gamma0OldWell33_34ToCanonical',[])==imp(mf['WellOutput'],nf['WellOutput'])
for row,key in((29,'AppSource'),(31,'AppParameter'),(33,'AppOutput')):
 assert invoke('app','c1Gamma0AppRowToCanonical',[t('NUM',row)])==imp(mf[key],nf[key])
 assert invoke('app','c1Gamma0CanonicalAppToRow',[t('NUM',row)])==imp(nf[key],mf[key])
for i,row in enumerate(range(31,37)):
 assert invoke('domains','domainProbe2ToFresh',[t('NUM',row),t('NUM',row+1)])==imp(mf['domains'][i],nf['domains'][i])
 assert invoke('domains','domainFreshToProbe2',[t('NUM',row),t('NUM',row+1)])==imp(nf['domains'][i],mf['domains'][i])
def checklink(c):
 assert c['parent_pins']==pins and c['source_P0_Gamma1']==[9149,8795,7073,6173]
 assert c['aligned_c1_p_sha256']==OP and c['full_x0_sha256']==XP and c['whole_witness_sha256']==WP
 for key in('OriginalOldGamma1','OuterMemberAlignedOldGamma1','ActualGamma1'):assert imported(c,c['definitions'][key])==expecteddefs[key]
 ds=[];calls=[]
 for j,row in enumerate(c['proof']):
  assert time.monotonic()-START<25
  if row['rule']=='CALL':
   args=[imported(c,a)for a in row['args']];f=invoke(row['parent'],row['export'],args);calls.append((row['parent'],row['export'],tuple(args)))
  elif row['rule']=='MP':
   a,b=row['args'];assert 0<=a<j and 0<=b<j;left,right=splitimp(ds[a]);assert left==ds[b];f=right
  else:
   assert row['rule']=='GEN';x,p=row['args'];assert 0<=p<j;x=imported(c,x);label(x);f=t('Q',x,ds[p])
  assert imported(c,row['formula'])==f;ds.append(f)
 assert c['endpoint']==len(ds)-1 and ds[-1]==imported(c,c['output'])==imp(old,actual)
 for row in(29,31,33):
  for direction in('c1Gamma0AppRowToCanonical','c1Gamma0CanonicalAppToRow'):assert('app',direction,(t('NUM',row),))in calls
 return len(ds)
assert checklink(link)==130
negative=[]
def bad_link(name,edit):
 c=copy.deepcopy(link);edit(c)
 try:checklink(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('accepted',name))
for name in('c1Gamma0AppRowToCanonical','c1Gamma0CanonicalAppToRow'):
 i=next(i for i,r in enumerate(link['proof'])if r.get('parent')=='app'and r.get('export')==name and link['terms'][r['args'][0]]==['NUM',31]);other='c1Gamma0CanonicalAppToRow'if name=='c1Gamma0AppRowToCanonical'else'c1Gamma0AppRowToCanonical'
 bad_link('excluded-parameter wrong direction '+name,lambda c,i=i,other=other:c['proof'][i].__setitem__('export',other))
 bad_link('excluded-parameter wrong relation '+name,lambda c,i=i:c['proof'][i]['args'].__setitem__(0,c['terms'].index(['NUM',29])))
mi=next(i for i,r in enumerate(link['proof'])if r['rule']=='MP');gi=next(i for i,r in enumerate(link['proof'])if r['rule']=='GEN')
bad_link('MP self',lambda c:c['proof'][mi]['args'].__setitem__(0,mi));bad_link('GEN future',lambda c:c['proof'][gi]['args'].__setitem__(1,len(c['proof'])))
bad_link('GEN wrong binder',lambda c:c['proof'][gi]['args'].__setitem__(0,c['terms'].index(['NUM',1])))
bad_link('invented substitution',lambda c:c['proof'][0].__setitem__('rule','SUBST'));bad_link('invented parent',lambda c:c['proof'][0].__setitem__('parent','unverified'))
bad_link('wrong source clause',lambda c:c['source_P0_Gamma1'].__setitem__(1,8764));bad_link('wrong target clause',lambda c:c['source_P0_Gamma1'].__setitem__(3,6141));bad_link('bad parent pin',lambda c:c['parent_pins'].__setitem__('outer','0'*64))
bad_link('wrong endpoint',lambda c:c.__setitem__('output',c['definitions']['ActualGamma1']))
# Replay mutations of the new alpha proof, independently of the producer's checker.
for name in('HYP','SUBST','MPfuture','GENfuture','first_guard','last_guard','wrong_output'):
 c=copy.deepcopy(alpha);s=c['templates'][-1]
 if name in('HYP','SUBST'):s['proof'][0]['rule']=name
 elif name=='MPfuture':next(r for r in s['proof']if r['rule']=='MP')['args'][0]=len(s['proof'])
 elif name=='GENfuture':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 elif name=='first_guard':s['disequalities'].pop(0)
 elif name=='last_guard':s['disequalities'].pop()
 else:s['output']=c['definitions']['ActualGamma1']
 try:replay(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('alpha '+name)
 else:raise AssertionError(('accepted alpha',name))
for row in(5,37):
 try:invoke('app','c1Gamma0AppRowToCanonical',[t('NUM',row)])
 except AssertionError:negative.append('forbidden App row '+str(row))
 else:raise AssertionError('bad guard accepted')
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'PASS_C1_GAMMA1_NEW_ALPHA_SOURCE_AND_LINK_CONDITIONAL_ON_SEPARATE_SHARED_SOURCE_REVIEWS','linked_certificate_sha256':LP,'new_alpha_sha256':AP,'source_clauses':[8795,6173],'parent_templates':{k:len(c['templates'])for k,c in cs.items()},'alpha_new_rows':len(aroot['proof']),'alpha_literal_guards':len(aroot['disequalities']),'linked_rows':len(link['proof']),'linked_GEN':sum(r['rule']=='GEN'for r in link['proof']),'source_FV':[1,29],'alpha_roles':[[20,31],[12,32],[27,33],[28,34],[6,35],[7,36]],'negative_controls':negative,'seconds':time.monotonic()-START,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'New Gamma1 alpha and link independently checked. Shared App/Well source acceptance is delegated to epsilon Gamma0 review, not self-certified here. All actual finite parents nevertheless replayed. No full P0/P/U or kernel theorem.'};p=H/'c1-gamma1-independent-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
