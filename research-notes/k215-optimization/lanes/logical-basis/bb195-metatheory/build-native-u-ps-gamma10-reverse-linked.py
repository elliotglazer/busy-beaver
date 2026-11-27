"""Complete bounded reverse Gamma10 link at literal U-input PS scope."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,hashlib,json,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';Q=W/'lanes/q-machine/viable-alternative';start=time.monotonic()
setup=H/'setup-native-u-ps-gamma10.py';SETUP='f3b85a79c8c241d4ec6a5b6be26fc1be245ae926bfeee9619cd5afb4497d6e5e';assert hashlib.sha256(setup.read_bytes()).hexdigest()==SETUP
ctx={'__file__':str(setup)};exec(compile(setup.read_text(encoding='utf-8-sig'),str(setup),'exec'),ctx)
spec={
 'outer':(H/'native-u-ps-gamma10-outer-certificate.json','9862acf76bdf676e250f7761bd8914f42a5088b4381e7b0315db3ed7a107c03a'),
 'filter':(H/'native-u-ps-gamma10-filter-certificate.json','79b56ff38504c0abeb612ac036255aaf0decb113bd79be92f971d0bc2becad92'),
 'app':(H/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),
 'edge':(Q/'native-u-ps-gamma9-edge-certificate.json','712a78ba33f327d325ef0dcc1e99dfb1a596d7af815ff3166a5c2cbb0f1ac46b'),
 'well_output':(H/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),
 'wellA':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),
 'wellB':(E/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),
 'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
certs={k:load(*v)for k,v in spec.items()};rp=H/'check-native-library-q218.py';body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={}
for a,c in certs.items():
 assert time.monotonic()-start<25 and not any(r['rule']=='CODE_ALIAS_R00'for s in c['templates']for r in s['proof'])
 verified[a],_,_,_=replay(c)
terms=[];pool={}
def t(k,*a):
 z=(k,*a)
 if z not in pool:assert len(terms)<12000;pool[z]=len(terms);terms.append(list(z))
 return pool[z]
def ci(c,j,binding=None):
 binding=binding or{}
 @lru_cache(None)
 def go(k):
  if k in binding:return binding[k]
  z=c['terms'][k]
  if z[0]=='NUM':return t(*z)
  assert z[0]in('I','Q','R','E');return t(z[0],go(z[1]),go(z[2]))
 return go(j)
@lru_cache(None)
def ai(a):
 if a[0]=='F':return t('NUM',1)
 if a[0]=='R':return t('R',t('NUM',a[1]),t('NUM',a[2]))
 if a[0]=='I':return t('I',ai(a[1]),ai(a[2]))
 assert a[0]=='Q';return t('Q',t('NUM',a[1]),ai(a[2]))
old,new,middle,oldfilter,partial,actualfilter=[ai(ctx[k])for k in('old','new','middle','oldfilter','partial')]+[ai(ctx['pb']['Filter'])]
outer=certs['outer'];fil=certs['filter']
assert ci(outer,outer['definitions']['OriginalOldGamma10At26'])==old and ci(outer,outer['definitions']['OuterAlignedOldGamma10'])==middle
assert ci(fil,fil['definitions']['OuterAlignedOldGamma10Filter'])==oldfilter and ci(fil,fil['definitions']['MembersInnerAlignedOldGamma10Filter'])==partial
assert ci(ctx['S'],12200)==new and ci(ctx['S'],12175)==actualfilter
rows=[]
def native(alias,name,args):
 c=certs[alias];sc=verified[alias][name];assert len(sc['parameters'])==len(args)and not sc['guards'];binding=dict(zip(sc['parameters'],args))
 for a,b in sc['disequalities']:
  u,v=terms[ci(c,a,binding)],terms[ci(c,b,binding)];assert u[0]==v[0]=='NUM'and u[1]!=v[1]
 return ci(c,sc['output'],binding)
def call(alias,name,args=()):
 f=native(alias,name,args);rows.append({'rule':'CALL','parent':alias,'export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(a,b):
 z=terms[rows[a]['formula']];assert z[0]=='I'and z[1]==rows[b]['formula'];rows.append({'rule':'MP','args':[a,b],'formula':z[2]});return len(rows)-1
def gen(z,p):
 assert terms[z][0]=='NUM';rows.append({'rule':'GEN','args':[z,p],'formula':t('Q',z,rows[p]['formula'])});return len(rows)-1
def compose(p,q):
 a,b=terms[rows[p]['formula']],terms[rows[q]['formula']];assert a[0]==b[0]=='I'and a[2]==b[1]
 return mp(mp(call('ops','composition',(a[1],a[2],b[2])),p),q)
leaves={}
def register(alias,name,args=()):
 f=native(alias,name,args);z=terms[f];assert z[0]=='I';leaves[z[1],z[2]]=(alias,name,args)
register('wellA','oldWell28Support29ToActual10037');register('wellB','oldWell30Support31ToActual10861');register('well_output','actual11618ToOldWell32Support33')
for alias,vals in [('app',(26,32)),('edge',(28,30))]:
 for value in vals:
  for name in certs[alias]['roots']:register(alias,name,(t('NUM',value),))
for row,key in ((28,'EdgeA'),(30,'EdgeB')):
 assert native('edge','uPSGamma9EdgeOldToActual',(t('NUM',row),))==t('I',ai(ctx['pmm'][key]),ai(ctx['pb'][key]))
 assert native('edge','uPSGamma9EdgeActualToOld',(t('NUM',row),))==t('I',ai(ctx['pb'][key]),ai(ctx['pmm'][key]))
for value in range(28,37):
 for name in('domainProbe2ToFresh','domainFreshToProbe2'):register('domains',name,(t('NUM',value),t('NUM',value+1)))
for name in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'):register('ops',name,(t('NUM',34),t('NUM',35)))
@lru_cache(None)
def prove(a,b):
 assert time.monotonic()-start<25
 if a==b:return call('ops','gamma0Identity',(a,))
 if(a,b)in leaves:
  alias,name,args=leaves[a,b];return call(alias,name,args)
 if(a,b)==(actualfilter,oldfilter):return compose(prove(a,partial),call('filter','membersInnerAlignedOldUPGamma10FilterToOuterAlignedFilter'))
 x,y=terms[a],terms[b];assert x[0]==y[0],('unmatched constructors',a,b,x[0],y[0])
 if x[0]=='I':
  p=prove(y[1],x[1]);q=prove(x[2],y[2]);return mp(mp(call('ops','gamma0ImplicationCongruence',(x[1],y[1],x[2],y[2])),p),q)
 assert x[0]=='Q'and x[1]==y[1],('unmatched source leaf',a,b,x,y)
 p=prove(x[2],y[2]);return mp(call('ops','distribution',(x[2],y[2],x[1])),gen(x[1],p))
p=prove(new,middle);q=call('outer','outerAlignedOldUPGamma10ToOriginalOldGamma10');last=compose(p,q);out=t('I',new,old);assert rows[last]['formula']==out
pins={k:v[1]for k,v in spec.items()};defs={'ActualGamma10':new,'OuterAlignedOldGamma10':middle,'OriginalOldGamma10At26':old,'OuterAlignedOldGamma10Filter':oldfilter,'MembersInnerAlignedOldGamma10Filter':partial,'ActualGamma10Filter':actualfilter}
link={'format':'native-u-ps-gamma10-reverse-linked-v1','parent_pins':pins,'terms':terms,'proof':rows,'endpoint':last,'output':out,'definitions':defs,'actual_PS_P0_Gamma10':[12236,12230,12200],'old_P_P0_Gamma10':[7436,7385,7355],'meaning':'Complete exact reverse Gamma10 at U input P(S), literal12200 to capture-safe old7355 at free26. Whole intake B26->101 and outer101->30/inner30->102 plus subsequent102->36 are paid. All nine native parents replayed; no outer P binder alpha/full P/U or kernel claim.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==terms and c['definitions']==defs and c['actual_PS_P0_Gamma10']==[12236,12230,12200]and c['old_P_P0_Gamma10']==[7436,7385,7355]
 done=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=native(r['parent'],r['export'],r['args'])
  elif r['rule']=='MP':
   a,b=r['args'];assert 0<=a<j and 0<=b<j;z=terms[done[a]];assert z[0]=='I'and z[1]==done[b];f=z[2]
  else:
   assert r['rule']=='GEN';z,p=r['args'];assert 0<=p<j and terms[z][0]=='NUM';f=t('Q',z,done[p])
  assert f==r['formula'];done.append(f)
 assert c['endpoint']==len(done)-1 and done[-1]==c['output']==out
check(link);negative=[]
for mode in('wrong_pin','wrong_clause','reverse_output','HYP','SUBST','selfMP','GEN_forward','wrong_GEN','wrong_edge_first_row','wrong_edge_direction','wrong_Well','wrong_App_row','forbidden_App_row36','forbidden_edge_row37','reverse_probe','missing_filter_alpha'):
 c=copy.deepcopy(link)
 if mode=='wrong_pin':c['parent_pins']['edge']='0'*64
 elif mode=='wrong_clause':c['actual_PS_P0_Gamma10'][2]=12144
 elif mode=='reverse_output':c['output']=t('I',old,new)
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='wrong_GEN':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=t('NUM',26)
 elif mode=='wrong_edge_first_row':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='edge')['args'][0]=t('NUM',32)
 elif mode=='wrong_edge_direction':
  r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='edge');names=certs['edge']['roots'];r['export']=names[1]if r['export']==names[0]else names[0]
 elif mode=='wrong_Well':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='wellA')['parent']='well_output'
 elif mode=='wrong_App_row':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app')['args'][0]=t('NUM',28)
 elif mode=='forbidden_App_row36':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app')['args'][0]=t('NUM',36)
 elif mode=='forbidden_edge_row37':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='edge')['args'][0]=t('NUM',37)
 elif mode=='reverse_probe':next(r for r in c['proof']if r['rule']=='CALL'and r['export']=='neighborhoodProbe4096To100')['export']='neighborhoodProbe100To4096'
 else:next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='filter')['export']='unpaidAlpha'
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
 else:raise AssertionError(('accepted corruption',mode))
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-start<25
p=H/'native-u-ps-gamma10-reverse-linked-certificate.json';assert not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'COMPLETE_U_PS_GAMMA10_NATIVE_LINK_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'rows':len(rows),'terms':len(terms),'parent_templates':{k:len(v)for k,v in verified.items()},'parent_pins':pins,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':SETUP,'old_source_fields':ctx['oldparts'],'actual_source_fields':ctx['newparts'],'scope':link['meaning']}
p=H/'native-u-ps-gamma10-reverse-linked-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
