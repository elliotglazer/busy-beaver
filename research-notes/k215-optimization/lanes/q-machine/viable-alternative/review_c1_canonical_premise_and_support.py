"""Independent native and literal-source audit of the C1 input link and support leaf."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
spec={
 'link':(K/'native-c1-canonical-premise-supplied-witness-linked-certificate.json','e1801ba8836bf9c4e1f3d7f0795af203ce8faed4c8deb40710e95db0cdda42f5'),
 'support':(K/'native-actual-c1-witness-support-certificate.json','0cfbb305967f5578506fd872d31124755eb0a9556d308685936254bd78a2eca5'),
 'fun':(K/'native-c1-canonical-fun-input-linked-certificate.json','132bcefa0deaa7d922c0045a506fc2d9bc933f71ceea8234a57f736bb85184b3'),
 'empty':(K/'native-c2-canonical-empty-antecedent-certificate.json','18dfa1772d64443596b5ef79668bfb057b3b9c185940ea03d6d1f9371d1271c5'),
 'range':(K/'native-c1-canonical-range-input-certificate.json','81e30fb2892303a5947e6ac4ea74237f1150fb661434da1da2df6c6265f4b1c6'),
 'total':(K/'native-c1-canonical-total-input-certificate.json','9118b4d8a643da3204074138ebf374fecf5905c54b903317f2e6a8d35e4a10ec'),
 'conjunction':(E/'native-c2-conjunction-adapter-certificate.json','dffbc09ccc49a8c36cb8d68c8d14f995539387f6cf3bc67245da2e05d851993f'),
 'logic':(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'witness':(K/'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'),
 'x0':(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')}
C={}
for name,(p,h)in spec.items():
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==h;C[name]=json.loads(raw)
# Validate closed term DAGs independently of any producer's term interning.
for name,c in C.items():
 seen=set()
 for j,t in enumerate(c['terms']):
  assert tuple(t)not in seen;seen.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0
  elif t[0]=='VAR':assert len(t)==3 and all(type(s)is str for s in t[1:])
  else:assert t[0]in('R','E','I','Q')and len(t)==3 and all(type(i)is int and 0<=i<j for i in t[1:])
# Exact original native reader with its narrow numeric R(0,0)=1 alias only.
rp=M/'check-native-irreflexivity-r00.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89';body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay_alias']
proved={};native_counts={}
for name in('empty','range','total','conjunction','logic','witness','support'):
 done,sizes,depths,counts=replay(C[name]);proved[name]=done;native_counts[name]={'templates':len(done),'rules':dict(counts)}
# Independent shared syntax, not the producer's IDs or claimed definitions.
ts=[];pool={}
def mk(*t):
 if t not in pool:pool[t]=len(ts);ts.append(t)
 return pool[t]
def imp(c,j,binding=()):
 binding=dict(binding)
 @lru_cache(None)
 def go(i):
  if i in binding:return binding[i]
  t=c['terms'][i]
  if t[0]=='NUM':return mk(*t)
  assert t[0]in('R','E','I','Q'),('unbound parameter',t)
  return mk(t[0],go(t[1]),go(t[2]))
 return go(j)
N=lambda n:mk('NUM',n);F=N(1);I=lambda a,b:mk('I',a,b);Q=lambda x,a:mk('Q',N(x),a);R=lambda a,b:mk('R',N(a),N(b));Not=lambda a:I(a,F);And=lambda a,b:Not(I(a,Not(b)));Iff=lambda a,b:And(I(a,b),I(b,a));Or=lambda a,b:I(Not(a),b);Ex=lambda x,a:Not(Q(x,Not(a)))
def arr(j):assert ts[j][0]=='I';return ts[j][1:]
def both(j):p,f=arr(j);assert f==F;a,nb=arr(p);b,f=arr(nb);assert f==F;return a,b
def ex(j,z):q,f=arr(j);assert f==F and ts[q][0]=='Q'and ts[ts[q][1]]==('NUM',z);b,f=arr(ts[q][2]);assert f==F;return b
def allD(j,z):t=ts[j];assert t[0]=='Q'and ts[t[1]]==('NUM',z);return arr(t[2])
@lru_cache(None)
def fv(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ts[a][1]for a in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
# Recover exact source from the literal C1 scope and actual whole witness.
X=C['x0'];O=C['witness'];assert X['roots']['EmptyClass_X17']==284 and X['roots']['X0Composition_X17']==9457
canonEC=imp(X,284);j=imp(X,9457)
for z,n in((19,4),(21,4),(23,3),(25,3)):
 for v in(z,z+1):_,j=allD(j,v)
 for k in range(n):_,j=arr(j)
canonicalPremise,canonicalOut=arr(j);canonFun,canonG=both(canonicalPremise)
assert canonFun==imp(X,8258)and canonG==imp(X,8317)and canonicalOut==imp(X,9426)
nd27,j=both(ex(canonicalOut,27));nd28,j=both(ex(j,28));nwell,j=both(j);np,j=both(j);nu,j=both(j);nf,ncompose=both(j)
for got,idx in zip((nd27,nd28,nwell,np,nu,nf,ncompose),(589,594,2210,7079,9325,9385,9402)):assert got==imp(X,idx)
wr=proved['witness']['c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed'];oldPremise,actualOut=arr(imp(O,wr['output']));oldEC,oldFun=both(oldPremise)
assert oldPremise==imp(O,O['definitions']['SourcePremise'])and oldEC==imp(O,33242)and oldFun==imp(O,34019)
od27,j=both(ex(actualOut,27));supportBody=ex(j,28);oldBundle,graphs=both(supportBody);od28,j=both(oldBundle);owell,j=both(j);op,j=both(j);ou,j=both(j);ocl,j=both(j);oec,ona=both(j);ofun,ocompose=both(graphs)
assert supportBody==imp(O,34383)
for got,idx in zip((od27,od28,owell),(6544,6548,6563)):assert got==imp(O,idx)
for key,v in(('P_row3',op),('U_row3',ou),('Class_row3',ocl),('EmptyClass_row3',oec),('NoApp_empty3',ona),('Fun_h3_X11_Z12',ofun),('Compose_g32_f31_h3',ocompose)):assert imp(O,O['definitions'][key])==v
assert fv(actualOut)=={1,17,21,23,25}
# Independent definitions of old domains, canonical domains and old/canonical Well.
def dom(x):return Q(2,I(R(1,2),R(x,2)))
def al(x,a):return Q(x,I(dom(x),a))
def ed(x,a):return Ex(x,And(dom(x),a))
def nb(x,y,p=100):return And(Q(p,Iff(R(x,p),R(y,p))),Q(p,Iff(R(p,x),R(p,y))))
def single(x,s):return al(10,Iff(R(s,10),nb(10,x)))
def double(x,y,s):return al(10,Iff(R(s,10),Or(nb(10,x),nb(10,y))))
def pair(x,y,p):return ed(8,ed(9,And(single(x,8),And(double(x,y,9),double(8,9,p)))))
def well(x,s):return al(5,al(6,al(7,I(And(R(x,5),pair(6,7,5)),And(R(s,6),R(s,7))))))
def hd(x,d):z=19+d;return Q(z,I(R(1,z),R(x,z)))
def ha(d,fn):z=19+d;return Q(z,I(hd(z,d+1),fn(z,d+1)))
def he(d,fn):z=19+d;return Ex(z,And(hd(z,d+1),fn(z,d+1)))
def hs(x,s,d):return ha(d,lambda z,dd:Iff(R(s,z),nb(z,x,4096)))
def hb(x,y,s,d):return ha(d,lambda z,dd:Iff(R(s,z),Or(nb(z,x,4096),nb(z,y,4096))))
def hp(x,y,p,d):return he(d,lambda s,dd:he(dd,lambda t,ddd:And(hs(x,s,ddd),And(hb(x,y,t,ddd),hb(s,t,p,ddd)))))
def hw(x,s,d):return ha(d,lambda p,dd:ha(dd,lambda u,ddd:ha(ddd,lambda v,dddd:I(And(R(x,p),hp(u,v,p,dddd)),And(R(s,u),R(s,v))))))
assert (od27,od28,owell)==(dom(27),dom(28),well(27,28))
assert (nd27,nd28,nwell)==(hd(27,9),hd(28,10),hw(27,28,10))
assert ts[ts[nd27][1]]==('NUM',28)and fv(nd27)=={1,27}and fv(nd28)=={1,28}and fv(nwell)=={1,27,28}
# Actual finite parent calls, including all guard instantiations.
exports={'empty':'canonicalEmptyClass17ToC2WitnessAntecedent','range':'canonicalC1Range23X17Y19ToOldCompositionRange','total':'canonicalC1Total23X17Y19ToOldCompositionTotal','conjunction':'nativeConjunctionMapForC2','logic':'composition','witness':'c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed'}
def call_native(name,export,args):
 assert export==exports[name];sc=proved[name][export];assert len(args)==len(sc['parameters'])and not sc['guards'];binding=list(zip(sc['parameters'],args))
 for a,b in sc['disequalities']:
  x,y=ts[imp(C[name],a,binding)],ts[imp(C[name],b,binding)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return imp(C[name],sc['output'],binding)
def replay_link(c,aliases,final,count,fun_result=None):
 out=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   name=aliases[r['parent']];args=[imp(c,v)for v in r['args']]
   if name=='fun':assert r['export']=='canonicalC1FunToOldCompositionFun'and not args and fun_result is not None;f=fun_result
   else:f=call_native(name,r['export'],args)
  else:
   assert r['rule']=='MP';a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;ant,f=arr(out[a]);assert ant==out[b]
  assert f==imp(c,r['formula']);out.append(f)
 assert len(out)==count and c['endpoint']==count-1 and out[-1]==imp(c,c['output'])==final
 return out[-1]
fun_expected=I(canonFun,oldFun)
def check_fun(c):
 assert c['parent_pins']=={'range':spec['range'][1],'total':spec['total'][1],'adapter':spec['conjunction'][1]}
 assert c['full_x0_sha256']==spec['x0'][1]and c['actual_witness_sha256']==spec['witness'][1]
 assert imp(c,c['definitions']['CanonicalC1Fun23X17Y19'])==canonFun and imp(c,c['definitions']['OldCompositionFun23X17Y19'])==oldFun
 return replay_link(c,{'range':'range','total':'total','adapter':'conjunction'},fun_expected,5)
fun_result=check_fun(C['fun']);main_expected=I(And(canonEC,canonFun),actualOut)
def check_main(c):
 assert c['parent_pins']=={k:spec[k][1]for k in('empty','range','total','conjunction','logic','witness','fun')}
 assert c['full_x0_sha256']==spec['x0'][1]
 expect={'CanonicalEmptyClass17':canonEC,'CanonicalInputFun23X17Y19':canonFun,'CanonicalCompositionPremise':And(canonEC,canonFun),'OldCompositionPremise':oldPremise,'ActualSameWitness27_28':actualOut,'OldOutputFun27X17Z21':ofun,'OldOutputCompose25_23_27':ocompose}
 assert set(c['definitions'])==set(expect)
 for key,v in expect.items():assert imp(c,c['definitions'][key])==v
 assert call_native('empty',exports['empty'],[])==I(canonEC,oldEC)
 return replay_link(c,{k:k for k in('empty','conjunction','logic','witness','fun')},main_expected,9,fun_result)
check_main(C['link']);assert fv(And(canonEC,canonFun))=={1,17,19,23}
S=C['support'];P=C['logic'];supportExpected=I(And(od27,And(od28,owell)),And(nd27,And(nd28,nwell)))
def check_support(c,native=True):
 assert c['parent_certificate_sha256']==spec['logic'][1]and c['old_witness_sha256']==spec['witness'][1]and c['full_x0_sha256']==spec['x0'][1]
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and len(c['templates'])==98
 sc=c['templates'][-1];assert sc['name']=='actualC1WitnessSupportToCanonicalSupport'and c['roots']==[sc['name']]
 assert not sc['parameters']and not sc['guards'];assert imp(c,sc['output'])==supportExpected
 expect={'OldType27_28':And(od27,And(od28,owell)),'CanonicalC1Type27_28':And(nd27,And(nd28,nwell)),'OldDomain27':od27,'OldDomain28':od28,'OldWell27_28':owell,'CanonicalC1Domain27':nd27,'CanonicalC1Domain28':nd28,'CanonicalC1Well27_28':nwell}
 assert set(c['definitions'])==set(expect)
 for key,v in expect.items():assert imp(c,c['definitions'][key])==v
 for a,b in sc['disequalities']:
  aa,bb=c['terms'][a],c['terms'][b];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1]
 assert len(sc['disequalities'])==113 and len(sc['proof'])==9037
 assert all(r['rule']in('CALL','MP','GEN','SYM')for r in sc['proof'])
 if native:replay(c)
 return sc
sr=check_support(S,False)
# Show the paid binder28 change exists in the actual closed native proof.
gens=[r for r in sr['proof']if r['rule']=='GEN'and S['terms'][r['args'][0]]==['NUM',28]]
assert len(gens)==3 and any(r['rule']=='CALL'and r['args'][0]=='nativeAlphaLiftQuantifiedInputs'for r in sr['proof'])
negative=[]
def bad(name,base,edit,check):
 assert time.monotonic()-start<25
 c=copy.deepcopy(C[base]);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted mutation',name))
bad('main_wrong_witness_pin','link',lambda c:c['parent_pins'].__setitem__('witness','0'*64),check_main)
bad('main_open_HYP','link',lambda c:c['proof'][1].__setitem__('rule','HYP'),check_main)
bad('main_invented_export','link',lambda c:c['proof'][7].__setitem__('export','canonical_C1'),check_main)
bad('main_drop_EC','link',lambda c:c['proof'][0]['args'].__setitem__(0,c['definitions']['CanonicalInputFun23X17Y19']),check_main)
bad('main_support_as_consequent','link',lambda c:c['definitions'].__setitem__('ActualSameWitness27_28',c['definitions']['OldOutputFun27X17Z21']),check_main)
for j in(2,4,6,8):bad('main_self_MP_'+str(j),'link',lambda c,j=j:c['proof'][j]['args'].__setitem__(0,j),check_main)
bad('fun_invented_parent','fun',lambda c:c['proof'][1].__setitem__('parent','fun'),check_fun)
bad('fun_reverse_range','fun',lambda c:c['proof'][0]['args'].reverse(),check_fun)
bad('fun_self_MP','fun',lambda c:c['proof'][4]['args'].__setitem__(1,4),check_fun)
bad('support_bad_source_pin','support',lambda c:c.__setitem__('old_witness_sha256','0'*64),check_support)
bad('support_swap_domains','support',lambda c:c['definitions'].__setitem__('CanonicalC1Domain27',c['definitions']['CanonicalC1Domain28']),check_support)
bad('support_HYP','support',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),replay)
def capture(c):
 ids={tuple(t):i for i,t in enumerate(c['terms'])};r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN'and c['terms'][r['args'][0]]==['NUM',28]);r['args'][0]=ids['NUM',27]
bad('support_bound28_captured_as27','support',capture,replay)
def wrong_probe(c):next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe100To4096')['args'][0]='neighborhoodProbe4096To100'
bad('support_wrong_probe_direction','support',wrong_probe,replay)
for j in(0,56,112):bad('support_missing_guard_'+str(j),'support',lambda c,j=j:c['templates'][-1]['disequalities'].pop(j),replay)
assert time.monotonic()-start<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_CANONICAL_PREMISE_AND_SUPPORT_PASS','pins':{k:h for k,(p,h)in spec.items()},'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'native_parents':native_counts,'nested_fun_rows':5,'main_rows':9,'main_exact_source':{'EC':284,'Fun':8258,'old_premise':34377,'old_support_body':34383,'witness_binders':[27,28]},'support_exact_source':{'old':[6544,6548,6563],'canonical':[589,594,2210],'root_rows':9037,'literal_guards':113,'closed_GEN28_rows':3},'negative_controls':negative,'seconds':time.monotonic()-start,'scope':'Exact canonical input to unchanged actual old C1 witness; separate support-field conversion. Old P/U and graph output retained; no same-witness assembly or full C1/X0/kernel result.'}
with(H/'c1-canonical-premise-and-support-independent-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

