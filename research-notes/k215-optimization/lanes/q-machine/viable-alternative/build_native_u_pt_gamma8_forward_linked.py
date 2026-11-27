"""Complete bounded forward Gamma8 link at exact output-PT scope."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,hashlib,json,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';Q=H;M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
setup=H/'setup_native_u_pt_gamma8.py';SETUP='1c16dbaf44646aedd4a8007eb3e74b7807295b0be3f2cb9bf235976a856a7d04';assert hashlib.sha256(setup.read_bytes()).hexdigest()==SETUP
ctx={'__file__':str(setup)};exec(compile(setup.read_text(encoding='utf-8-sig'),str(setup),'exec'),ctx)
spec={
 'outer':(H/'native-u-output-pt-gamma8-outer-certificate.json','eca7455f697da9ee78898ca3b594f2f20bd9a58e88767e213cb274d693e00609'),
 'filter':(H/'native-u-output-pt-gamma8-filter-certificate.json','64d4fb5b7390bdd880988f5916f746fbfb0b9ca52df1f093bcd3a1c99aabe947'),
 'app':(H/'native-u-output-pt-gamma2-app-certificate.json','93b738d3d5cc04769ef52204ba2ebe2cf43068989dc55e5eecba688620b5916e'),
 'diagonal':(H/'native-u-output-pt-gamma8-diagonal-certificate.json','3ce55ae99e458357f62f10680dc4d0c8ac00daf678026dc9c288248121bb64b2'),
 'edge':(H/'native-u-output-pt-gamma8-edge-certificate.json','fe017ae396879030ae6efd82158115ab1c505fd210b2238597f1a6ae115003e0'),
 'well_output':(H/'native-u-output-pt-gamma2-well-certificate.json','de0947cb5ab81d4a80014bcbaebaccaab4ac4e3d6be2a558d7b65689c7d2eb73'),
 'wellA':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),
 'wellB':(M/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),
 'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}

def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
certs={k:load(*v)for k,v in spec.items()};rp=M/'check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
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
assert ci(outer,outer['definitions']['OldOutputPTGamma8At28'])==old and ci(outer,outer['definitions']['OuterAlignedOldGamma8'])==middle
assert ci(fil,fil['definitions']['OuterAlignedOldGamma8Filter'])==oldfilter and ci(fil,fil['definitions']['MembersInnerAlignedOldGamma8Filter'])==partial
assert ci(ctx['S'],12966)==new and ci(ctx['S'],12941)==actualfilter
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
register('wellA','actual10861ToOldWell30Support31');register('wellB','actual11618ToOldWell32Support33');register('well_output','oldWell34Support35ToActual12546')
for alias,vals in [('app',(28,34)),('diagonal',(30,)),('edge',(32,))]:
 for value in vals:
  for name in certs[alias]['roots']:register(alias,name,(t('NUM',value),))
for value in range(30,39):
 for name in('domainProbe2ToFresh','domainFreshToProbe2'):register('domains',name,(t('NUM',value),t('NUM',value+1)))
for name in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'):register('ops',name,(t('NUM',36),t('NUM',37)))
@lru_cache(None)
def prove(a,b):
 assert time.monotonic()-start<25
 if a==b:return call('ops','gamma0Identity',(a,))
 if(a,b)in leaves:
  alias,name,args=leaves[a,b];return call(alias,name,args)
 if(a,b)==(oldfilter,actualfilter):return compose(call('filter','outerAlignedOutputPTGamma8FilterToMembersInnerAligned'),prove(partial,b))
 x,y=terms[a],terms[b];assert x[0]==y[0],('unmatched constructors',a,b,x[0],y[0])
 if x[0]=='I':
  p=prove(y[1],x[1]);q=prove(x[2],y[2]);return mp(mp(call('ops','gamma0ImplicationCongruence',(x[1],y[1],x[2],y[2])),p),q)
 assert x[0]=='Q'and x[1]==y[1],('unmatched source leaf',a,b,x,y)
 p=prove(x[2],y[2]);return mp(call('ops','distribution',(x[2],y[2],x[1])),gen(x[1],p))
p=call('outer','oldOutputPTGamma8ToOuterAligned');q=prove(middle,new);last=compose(p,q);out=t('I',old,new);assert rows[last]['formula']==out
pins={k:v[1]for k,v in spec.items()};defs={'ActualGamma8':new,'OuterAlignedOldGamma8':middle,'OldOutputPTGamma8At28':old,'OuterAlignedOldGamma8Filter':oldfilter,'MembersInnerAlignedOldGamma8Filter':partial,'ActualGamma8Filter':actualfilter}
link={'format':'native-u-output-pt-gamma8-forward-linked-v1','parent_pins':pins,'terms':terms,'proof':rows,'endpoint':last,'output':out,'definitions':defs,'actual_PT_P0_Gamma8':[13164,13158,12966],'old_P_P0_Gamma8':[7457,7385,7161],'paid_old_PT':1214,'whole_substitution':[17,28],'meaning':'Complete exact forward Gamma8 from whole old P0 at free28 to outputPT literal12966. A12->30 capture repair inner30->101 and subsequent101->38 are paid. All ten native parents replayed; no outer P binder alpha/full P/U or kernel claim.'}
def check(c):
 assert c['paid_old_PT']==1214 and c['whole_substitution']==[17,28]
 assert c['parent_pins']==pins and c['terms']==terms and c['definitions']==defs and c['actual_PT_P0_Gamma8']==[13164,13158,12966]and c['old_P_P0_Gamma8']==[7457,7385,7161]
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
for mode in('wrong_pin','wrong_clause','reverse_output','HYP','SUBST','selfMP','GEN_forward','wrong_GEN','wrong_diagonal_direction','wrong_edge_direction','wrong_Well','wrong_App_row','forbidden_App_row38','forbidden_edge_row39','reverse_probe','missing_filter_alpha'):
 c=copy.deepcopy(link)
 if mode=='wrong_pin':c['parent_pins']['diagonal']='0'*64
 elif mode=='wrong_clause':c['actual_PT_P0_Gamma8'][2]=12144
 elif mode=='reverse_output':c['output']=t('I',new,old)
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='wrong_GEN':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=t('NUM',28)
 elif mode in('wrong_diagonal_direction','wrong_edge_direction'):
  alias='diagonal'if mode=='wrong_diagonal_direction'else'edge';r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']==alias);names=certs[alias]['roots'];r['export']=names[1]if r['export']==names[0]else names[0]
 elif mode=='wrong_Well':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='wellA')['parent']='well_output'
 elif mode=='wrong_App_row':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app')['args'][0]=t('NUM',30)
 elif mode=='forbidden_App_row38':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app')['args'][0]=t('NUM',38)
 elif mode=='forbidden_edge_row39':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='edge')['args'][0]=t('NUM',39)
 elif mode=='reverse_probe':next(r for r in c['proof']if r['rule']=='CALL'and r['export']=='neighborhoodProbe4096To100')['export']='neighborhoodProbe100To4096'
 else:next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='filter')['export']='unpaidAlpha'
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
 else:raise AssertionError(('accepted corruption',mode))
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-start<25
p=H/'native-u-output-pt-gamma8-forward-linked-certificate.json';assert not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'COMPLETE_OUTPUT_PT_GAMMA8_NATIVE_LINK_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'rows':len(rows),'terms':len(terms),'parent_templates':{k:len(v)for k,v in verified.items()},'parent_pins':pins,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':SETUP,'old_source_fields':ctx['oldparts'],'actual_source_fields':ctx['newparts'],'scope':link['meaning']}
p=H/'native-u-output-pt-gamma8-forward-linked-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
