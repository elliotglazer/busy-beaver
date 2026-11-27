"""One-purpose independent replay of the concrete C2 Fun linked proof."""
from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
W=Path(__file__).resolve().parents[3];H=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
started=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
pins={'range':'f2a4662f9955d27d91e9d513a55261550c31831c0d07728f3afeb1b0a4f799d6','total':'7d6e3ad7969b887213dcbbad26d792fdf820af6a224ceb5460a3ed7ac602a81a','adapter':'dffbc09ccc49a8c36cb8d68c8d14f995539387f6cf3bc67245da2e05d851993f'}
filenames={'range':'native-actual-c2-range-conversion-certificate.json','total':'native-actual-c2-total-conversion-certificate.json','adapter':'native-c2-conjunction-adapter-certificate.json'}
exports={'range':'oldRange22X17Y20ToActualC2Range','total':'oldTotal22X17Y20ToActualC2Total','adapter':'nativeConjunctionMapForC2'}
LP='8d7d3aa095f7d2b9f7d5378ebe797cecca404ab5bd47196f3de856fc7e4bc429';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
parents={k:load(H/filenames[k],v) for k,v in pins.items()};L=load(H/'native-actual-c2-fun-linked-certificate.json',LP);X=load(K/'x0-full-definition-block-v1.json',XP);V=load(K/'native-c2-whole-witness-coordinate-certificate.json',WP);B=load(K/'native-neighborhood-probe-change-certificate.json',BP)
reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
assert hashlib.sha256((H/'review_native_implication_transport.py').read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
prefix=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 prefix.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
verified={};metrics={}
for key,c in parents.items():
 assert c['templates'][:97]==B['templates'] and c['terms'][:len(B['terms'])]==B['terms']
 assert c['parent_certificate_sha256']==BP
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 done,sizes,depths,counts=replay(c)
 assert exports[key] in done and exports[key] in c['roots']
 verified[key]=done
 s=done[exports[key]]
 assert s['guards']==[]
 assert len(s['parameters'])==(4 if key=='adapter' else 0)
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM' and c['terms'][a][1]!=c['terms'][b][1] for a,b in s['disequalities'])
 metrics[key]={'templates':len(done),'export_rows':len(s['proof']),'guards':len(s['disequalities']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]}
# Exact parametric adapter, not an assumed conjunction rule.
g=parents['adapter'];s=verified['adapter'][exports['adapter']];gp={tuple(t):j for j,t in enumerate(g['terms'])};gf=gp['NUM',1];GI=lambda a,b:gp['I',a,b];GA=lambda a,b:GI(GI(a,GI(b,gf)),gf)
a,aa,b,bb=s['parameters'];assert s['disequalities']==[] and s['output']==GI(GI(a,aa),GI(GI(b,bb),GI(GA(a,b),GA(aa,bb))))
def and_parts(c,j):
 ts=c['terms'];f=next(i for i,t in enumerate(ts) if t==['NUM',1])
 assert ts[j][0]=='I' and ts[j][2]==f
 k=ts[j][1];assert ts[k][0]=='I';a,nb=ts[k][1:]
 assert ts[nb][0]=='I' and ts[nb][2]==f
 return a,ts[nb][1]
def ex_body(c,j,v):
 ts=c['terms'];f=next(i for i,t in enumerate(ts) if t==['NUM',1])
 assert ts[j][0]=='I' and ts[j][2]==f
 q=ts[j][1];assert ts[q][0]=='Q' and ts[ts[q][1]]==['NUM',v]
 n=ts[q][2];assert ts[n][0]=='I' and ts[n][2]==f;return ts[n][1]
# Read the actual whole witness's exported conclusion, not its definitions map.
vsc=next(s for s in V['templates'] if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
vt=V['terms'];assert vt[vsc['output']][0]=='I'
vout=vt[vsc['output']][2];d22,e23=and_parts(V,ex_body(V,vout,22));support=ex_body(V,e23,23)
oldpayload,remainder=and_parts(V,support);wfun,wedge=and_parts(V,remainder)
assert (wfun,support)==(30939,31263)
# Literal Fun source conjuncts. The prior Range review independently navigates C2.
xrange,xtotal=and_parts(X,13385);assert xrange==13276

def check_link(c):
 assert time.monotonic()-started<24
 assert c['format']=='concrete-c2-fun-linked-native-dag-v1'
 assert c['parent_pins']==pins and c['exports']==exports
 assert c['full_x0_sha256']==XP and c['actual_fun_source_term']==13385
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)};assert len(pool)==len(ts)
 for j,t in enumerate(ts):
  if t[0]=='NUM':assert len(t)==2 and type(t[1]) is int and t[1]>=0
  else:assert t[0] in ('I','Q','R','E') and len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:])
 def imp(cert,j,binding=None):
  binding=binding or {}
  @lru_cache(None)
  def go(i):
   if i in binding:
    r=binding[i];assert type(r)is int and 0<=r<len(ts);return r
   t=cert['terms'][i]
   if t[0]=='NUM':return pool[tuple(t)]
   assert t[0] in ('I','Q','R','E')
   return pool[t[0],go(t[1]),go(t[2])]
  return go(j)
 f=pool['NUM',1];I=lambda a,b:pool['I',a,b];A=lambda a,b:I(I(a,I(b,f)),f)
 ro=imp(parents['range'],parents['range']['definitions']['OldFixedRange22X17Y20']);rn=imp(X,xrange)
 to=imp(parents['total'],parents['total']['definitions']['OldFixedTotal22X17Y20']);tn=imp(X,xtotal)
 assert rn==imp(parents['range'],parents['range']['definitions']['ActualC2Range']) and tn==imp(parents['total'],parents['total']['definitions']['ActualC2Total'])
 old=A(ro,to);new=A(rn,tn)
 assert new==imp(X,13385) and old==imp(V,wfun)
 assert c['definitions']=={'OldFixedFun22X17Y20':old,'ActualC2Fun':new,'OldRange':ro,'ActualRange':rn,'OldTotal':to,'ActualTotal':tn}
 checked=[];cost=[]
 for j,row in enumerate(c['proof']):
  if row['rule']=='CALL':
   key=row['parent'];assert key in verified and row['export']==exports[key]
   # Only actual replay results may supply the imported schema.
   sc=verified[key][row['export']];args=row['args'];assert len(args)==len(sc['parameters'])
   binding=dict(zip(sc['parameters'],args));assert sc['guards']==[]
   for x,y in sc['disequalities']:
    xx,yy=ts[imp(parents[key],x,binding)],ts[imp(parents[key],y,binding)]
    assert xx[0]==yy[0]=='NUM' and xx[1]!=yy[1]
   result=imp(parents[key],sc['output'],binding);sz=metrics[key]['tree_nodes']
  else:
   assert row['rule']=='MP' and len(row['args'])==2
   major,minor=row['args'];assert all(type(i)is int and 0<=i<j for i in (major,minor))
   a,b=checked[major],checked[minor];assert ts[a][0]=='I' and ts[a][1]==b
   result=ts[a][2];sz=1+cost[major]+cost[minor]
  assert result==row['formula'];checked.append(result);cost.append(sz)
 assert [r['rule'] for r in c['proof']]==['CALL','CALL','MP','CALL','MP']
 assert c['endpoint']==4 and checked[4]==c['output']==I(old,new)
 return {'local_terms':len(ts),'rows':len(checked),'output':checked[4],'old_fun':old,'actual_fun':new,'native_tree_nodes':cost[4]}
result=check_link(L);negative=[]
for mode in ('wrong_pin','unknown_export','reverse_range','link_self_import','wrong_adapter_arg','wrong_first_MP','wrong_second_MP','forward_MP','axiom_import','receipt_import','mapping_change','wrong_source','wrong_output'):
 c=copy.deepcopy(L)
 if mode=='wrong_pin':c['parent_pins']['range']='0'*64
 elif mode=='unknown_export':c['proof'][1]['export']='invented'
 elif mode=='reverse_range':c['proof'][1]['export']='actualC2RangeToOldRange22X17Y20'
 elif mode=='link_self_import':c['proof'][1]['parent']='link'
 elif mode=='wrong_adapter_arg':c['proof'][0]['args'][0]=c['definitions']['ActualRange']
 elif mode=='wrong_first_MP':c['proof'][2]['args'][1]=0
 elif mode=='wrong_second_MP':c['proof'][4]['args'][1]=1
 elif mode=='forward_MP':c['proof'][4]['args'][0]=4
 elif mode=='axiom_import':c['proof'][1]['rule']='AXIOM'
 elif mode=='receipt_import':c['proof'][1]={'rule':'RECEIPT','status':'PASS','formula':c['proof'][1]['formula']}
 elif mode=='mapping_change':c['terms'][c['definitions']['OldRange']][1]=c['definitions']['ActualRange']
 elif mode=='wrong_source':c['actual_fun_source_term']=13276
 else:c['output']=c['definitions']['ActualC2Fun']
 try:check_link(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(mode)
 else:raise AssertionError(('accepted link mutation',mode))
# These native-parent corruptions bypass the hash gate and must fail actual replay.
for key,mode in [('range','empty_proof'),('range','deleted_guard'),('total','axiomatized'),('total','deleted_guard'),('adapter','circular_call'),('adapter','open_HYP')]:
 c=copy.deepcopy(parents[key]);s=next(s for s in c['templates'] if s['name']==exports[key])
 if mode=='empty_proof':s['proof']=[]
 elif mode=='deleted_guard':s['disequalities'].pop(0)
 elif mode=='axiomatized':s['proof']=[{'rule':'AXIOM','args':[],'formula':s['output']}];s['endpoint']=0
 elif mode=='circular_call':next(r for r in s['proof'] if r['rule']=='CALL')['args'][0]=s['name']
 else:s['proof'][0]['rule']='HYP'
 try:replay(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(key+'_'+mode)
 else:raise AssertionError(('accepted parent mutation',key,mode))
assert time.monotonic()-started<25
result.update(status='INDEPENDENT_CONCRETE_C2_FUN_LINKED_NATIVE_PASS',linked_sha256=LP,parent_pins=pins,parent_replay_metrics=metrics,exact_source_fun=13385,actual_witness_sha256=WP,actual_witness_fun=30939,actual_witness_support_body=31263,strict_native_reader=True,negative_controls=negative,seconds=time.monotonic()-started,checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),scope='Finite linked native oldFun-to-actual-C2-Fun proof with actual replayed parents and exact witness-input binding. Not flattened, no new whole-witness proof review, no P/U/support or existential conversion, no X0/kernel closure.')
print(json.dumps(result,indent=2))
