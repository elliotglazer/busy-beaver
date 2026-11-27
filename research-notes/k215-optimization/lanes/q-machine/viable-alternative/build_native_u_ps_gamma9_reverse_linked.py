"""Complete modular reverse Gamma9 at literal U-input PS scope."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,hashlib,json,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';Q=W/'lanes/q-machine/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
seed=H/'setup_native_u_ps_gamma9.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='285f9b5c83cf6e7b0ae5fbfe772f65043c65efe8a0ef127df05782dfa4ec8a03'
ctx={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),ctx)
spec={
 'outer':(H/'native-u-ps-gamma9-outer-certificate.json','800ce32bee6b115b9f5e9e857b8126a7267b33e7f0065de0603a43af267e5a07'),
 'filter':(H/'native-u-ps-gamma9-filter-certificate.json','a0905db3d42067951c7a9ddb53e9b2441d5d0a863c754c3e8a889567a197f1f4'),
 'edge':(H/'native-u-ps-gamma9-edge-certificate.json','712a78ba33f327d325ef0dcc1e99dfb1a596d7af815ff3166a5c2cbb0f1ac46b'),
 'diagonal':(M/'native-u-ps-gamma8-diagonal-certificate.json','32300374437119a7ea33385b1036ba32880ecd21ca64b72933ea2d70e9ba4ca1'),
 'app':(M/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),
 'well_output':(M/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),
 'well_param':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),
 'well_second':(E/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),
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
old,new=ai(ctx['old']),ai(ctx['new']);outer=certs['outer'];middle=ci(outer,outer['definitions']['OuterAlignedOldGamma9']);assert ci(outer,outer['definitions']['OriginalOldGamma9At26'])==old
assert ci(ctx['S'],12144)==new
assert middle==ai(ctx['middle'])
filter_old=ai(ctx['oldfilter']);filter_partial=ai(ctx['partial']);filter_actual=ai(ctx['pb']['Filter'])
fc=certs['filter'];assert ci(fc,fc['definitions']['OuterAlignedOldGamma9Filter'])==filter_old and ci(fc,fc['definitions']['MembersInnerAlignedOldGamma9Filter'])==filter_partial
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
register('well_param','oldWell28Support29ToActual10037')
register('well_second','oldWell30Support31ToActual10861')
register('well_output','actual11618ToOldWell32Support33')
for name in certs['diagonal']['roots']:register('diagonal',name,(t('NUM',28),))
for name in certs['edge']['roots']:register('edge',name,(t('NUM',30),))
for value in(26,32):
 for name in certs['app']['roots']:register('app',name,(t('NUM',value),))
for value in range(28,37):
 for name in('domainProbe2ToFresh','domainFreshToProbe2'):register('domains',name,(t('NUM',value),t('NUM',value+1)))
for name in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'):register('ops',name,(t('NUM',34),t('NUM',35)))
@lru_cache(None)
def prove(a,b):
 assert time.monotonic()-start<25
 if a==b:return call('ops','gamma0Identity',(a,))
 if a==filter_actual and b==filter_old:
  p=prove(a,filter_partial);q=call('filter','membersInnerAlignedOldUPGamma9FilterToOuterAlignedFilter');return compose(p,q)
 if(a,b)in leaves:
  alias,name,args=leaves[a,b];return call(alias,name,args)
 x,y=terms[a],terms[b];assert x[0]==y[0],('unmatched constructors',a,b,x[0],y[0])
 if x[0]=='I':
  p=prove(y[1],x[1]);q=prove(x[2],y[2]);return mp(mp(call('ops','gamma0ImplicationCongruence',(x[1],y[1],x[2],y[2])),p),q)
 assert x[0]=='Q'and x[1]==y[1],('unmatched source leaf',a,b,x,y)
 p=prove(x[2],y[2]);return mp(call('ops','distribution',(x[2],y[2],x[1])),gen(x[1],p))
p=prove(new,middle);q=call('outer','outerAlignedOldUPGamma9ToOriginalOldGamma9');last=compose(p,q);out=t('I',new,old);assert rows[last]['formula']==out
pins={k:v[1]for k,v in spec.items()};defs={'ActualGamma9':new,'OuterAlignedOldGamma9':middle,'OuterAlignedFilter':filter_old,'MembersInnerAlignedFilter':filter_partial,'ActualFilter':filter_actual,'OriginalOldGamma9At26':old}
link={'format':'native-u-ps-gamma9-reverse-linked-v1','parent_pins':pins,'terms':terms,'proof':rows,'endpoint':last,'output':out,'definitions':defs,'actual_PS_P0_Gamma9':[12236,12230,12144],'old_P_P0_Gamma9':[7436,7385,7244],'meaning':'Complete exact reverse Gamma9 at U input P(S), literal12144 to capture-safe old7244 at free26. All ten native parents replayed; no outer P binder alpha/full P/U or kernel claim.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==terms and c['definitions']==defs and c['actual_PS_P0_Gamma9']==[12236,12230,12144]and c['old_P_P0_Gamma9']==[7436,7385,7244]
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
for mode in('wrong_pin','wrong_clause','reverse_output','HYP','selfMP','GEN_forward','wrong_GEN','wrong_diagonal_direction','wrong_Well','wrong_App_row','wrong_edge_order','forbidden_edge5','forbidden_edge37'):
 c=copy.deepcopy(link)
 if mode=='wrong_pin':c['parent_pins']['diagonal']='0'*64
 elif mode=='wrong_clause':c['actual_PS_P0_Gamma9'][2]=11894
 elif mode=='reverse_output':c['output']=t('I',old,new)
 elif mode=='HYP':c['proof'][0]['rule']='HYP'
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='wrong_GEN':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=t('NUM',26)
 elif mode=='wrong_diagonal_direction':
  r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='diagonal');r['export']='uPSGamma8DiagonalActualToOld'if r['export']=='uPSGamma8DiagonalOldToActual'else'uPSGamma8DiagonalOldToActual'
 elif mode=='wrong_Well':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='well_param')['parent']='well_output'
 elif mode=='wrong_App_row':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app')['args'][0]=t('NUM',28)
 elif mode=='wrong_edge_order':c['output']=t('I',ai(ctx['g']['parse'](ctx['S'],12038)),old)
 else:next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='edge')['args'][0]=t('NUM',5 if mode=='forbidden_edge5'else 37)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
 else:raise AssertionError(('accepted corruption',mode))
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-start<25
p=H/'native-u-ps-gamma9-reverse-linked-certificate.json';assert not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'COMPLETE_U_PS_GAMMA9_NATIVE_LINK_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'rows':len(rows),'terms':len(terms),'parent_templates':{k:len(v)for k,v in verified.items()},'parent_pins':pins,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':link['meaning']}
p=H/'native-u-ps-gamma9-reverse-linked-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
