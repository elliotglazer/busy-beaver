"""Independent source and closed native-DAG audit of the complete Gamma0 link."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,copy,ast,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
LP='fb09b3ea22f6d8a8e8b73d6bbead08884bf5acba3b10b64e29b0ca1cbb293993';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
spec={'outer':(E/'native-c2-gamma0-outer-alpha-certificate.json','e5e0045fbab70e715dec771cb6f9c11e5865ee695d8cae7d46d1e56c7b5e0330'),'filter':(E/'native-c2-gamma0-filter-core-certificate.json','83ffb03c6cda12a5d2b651518a6fb2c3b9ea0ddd176e22db99012baa5c60264d'),'well_param':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),'well_output':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576;assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
L=load(E/'native-c2-gamma0-linked-certificate.json',LP);X=load(K/'x0-full-definition-block-v1.json',XP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',WP);parents={k:load(p,h)for k,(p,h)in spec.items()}
assert L['parent_pins']=={k:h for k,(p,h)in spec.items()};assert L['full_x0_sha256']==XP and L['whole_witness_sha256']==WP
# Shared independent representation. Local proof terms are never mutated by checking.
ts=[];ix={}
def mk(*t):
 if t not in ix:ix[t]=len(ts);ts.append(t)
 return ix[t]
def import_(c,root,binding=()):
 mp=dict(binding)
 @lru_cache(None)
 def go(i):
  if i in mp:return mp[i]
  t=c['terms'][i]
  if t[0]=='NUM':assert type(t[1])is int and t[1]>=0;return mk(*t)
  assert t[0]in('I','Q','R','E'),('unbound variable',t)
  return mk(t[0],go(t[1]),go(t[2]))
 return go(root)
N=lambda n:mk('NUM',n);F=N(1);I=lambda a,b:mk('I',a,b);Q=lambda x,a:mk('Q',N(x),a);R=lambda x,y:mk('R',N(x),N(y));Not=lambda a:I(a,F);And=lambda a,b:Not(I(a,Not(b)));Iff=lambda a,b:And(I(a,b),I(b,a));Ex=lambda x,a:Not(Q(x,Not(a)));Or=lambda a,b:I(Not(a),b)
def im(j):assert ts[j][0]=='I';return ts[j][1:]
def both(j):p,f=im(j);assert f==F;a,n=im(p);b,f=im(n);assert f==F;return a,b
def ex(j,z):q,f=im(j);assert f==F;assert ts[q][0]=='Q'and ts[ts[q][1]]==('NUM',z);b,f=im(ts[q][2]);assert f==F;return b
def ad(j,z):t=ts[j];assert t[0]=='Q'and ts[t[1]]==('NUM',z);return im(t[2])
@lru_cache(None)
def fv(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
def rename_free(j,x,y):
 if x not in fv(j):return j
 t=ts[j]
 if t[0]=='R':return R(*(y if ts[v][1]==x else ts[v][1]for v in t[1:]))
 if t[0]=='I':return I(rename_free(t[1],x,y),rename_free(t[2],x,y))
 assert t[0]=='Q';z=ts[t[1]][1];assert z!=x and z!=y,('would capture',x,y,z);return Q(z,rename_free(t[2],x,y))
oldgamma=import_(O,6617);assert both(import_(O,O['definitions']['P0_bound11']))[0]==oldgamma
A=rename_free(oldgamma,17,24);B=import_(X,10767);assert fv(A)==fv(B)=={1,24}
# Recover actual output P11490 from C2, then its P0 body, then first clause.
j=import_(X,X['roots']['X0Constant_X17'])
for z in(19,20,21):_,j=ad(j,z)
for _ in range(5):_,j=im(j)
_,j=both(ex(j,22));_,j=both(ex(j,23));_,j=both(j);pgraph,_=both(j);assert pgraph==import_(X,11490)
j=pgraph
for z in(24,25):_,j=ad(j,z)
_,j=im(j);_,p0=im(j);assert p0==import_(X,11484)and both(p0)[0]==B
# Reconstruct old and actual complete Gamma0 definitions independently.
D=lambda x:Q(2,I(R(1,2),R(x,2)));All=lambda x,a:Q(x,I(D(x),a));ExD=lambda x,a:Ex(x,And(D(x),a))
def Nb(x,y,p=100):return And(Q(p,Iff(R(x,p),R(y,p))),Q(p,Iff(R(p,x),R(p,y))))
def Sing(x,s):return All(10,Iff(R(s,10),Nb(10,x)))
def Double(x,y,s):return All(10,Iff(R(s,10),Or(Nb(10,x),Nb(10,y))))
def Pair(x,y,p):return ExD(8,ExD(9,And(Sing(x,8),And(Double(x,y,9),Double(8,9,p)))))
def App(row,x,y):return ExD(5,And(R(row,5),Pair(x,y,5)))
def Well(row,s):return All(5,All(6,All(7,I(And(R(row,5),Pair(6,7,5)),And(R(s,6),R(s,7))))))
def Filter(row,out,param):return All(6,All(7,Iff(App(out,6,7),And(App(row,6,7),App(param,6,7)))))
expectedold=All(12,All(21,I(Well(12,21),ExD(22,ExD(23,And(Well(22,23),Filter(24,22,12)))))))
assert A==expectedold
middle=All(26,All(27,I(Well(26,27),ExD(28,ExD(29,And(Well(28,29),Filter(24,28,26)))))))
def hd(x,d):q=19+d;return Q(q,I(R(1,q),R(x,q)))
def ha(d,fn):v=19+d;return Q(v,I(hd(v,d+1),fn(v,d+1)))
def he(d,fn):v=19+d;return Ex(v,And(hd(v,d+1),fn(v,d+1)))
def hs(x,s,d):return ha(d,lambda k,dd:Iff(R(s,k),Nb(k,x,4096)))
def hb(x,y,s,d):return ha(d,lambda k,dd:Iff(R(s,k),Or(Nb(k,x,4096),Nb(k,y,4096))))
def hp(x,y,p,d):return he(d,lambda s,dd:he(dd,lambda t,ddd:And(hs(x,s,ddd),And(hb(x,y,t,ddd),hb(s,t,p,ddd)))))
def happ(row,x,y,d):return he(d,lambda p,dd:And(R(row,p),hp(x,y,p,dd)))
def hw(row,s,d):return ha(d,lambda p,dd:ha(dd,lambda x,ddd:ha(ddd,lambda y,dddd:I(And(R(row,p),hp(x,y,p,dddd)),And(R(s,x),R(s,y))))))
def hf(row,out,param,d):return ha(d,lambda x,dd:ha(dd,lambda y,ddd:Iff(happ(out,x,y,ddd),And(happ(row,x,y,ddd),happ(param,x,y,ddd)))))
expectednew=ha(7,lambda p,d:ha(d,lambda s,dd:I(hw(p,s,dd),he(dd,lambda out,ddd:he(ddd,lambda os,dddd:And(hw(out,os,dddd),hf(24,out,p,dddd)))))))
assert B==expectednew
assert import_(L,L['definitions']['OldAlignedGamma0'])==A and import_(L,L['definitions']['OuterRenamedGamma0'])==middle and import_(L,L['definitions']['ActualGamma0'])==B
assert import_(L,L['definitions']['OldAlignedFilter'])==Filter(24,28,26)
assert import_(L,L['definitions']['ActualFilter'])==import_(X,10747)==hf(24,28,26,11)
# Every finite parent is fully replayed with the strict reader, without R00 alias.
rp=M/'check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};parent_summary={}
for key,c in parents.items():
 assert time.monotonic()-start<25;done,sizes,depths,counts=replay(c);assert not counts.get('CODE_ALIAS_R00',0);verified[key]=done;parent_summary[key]={'templates':len(done),'native_rows':sum(len(s['proof'])for s in c['templates'])}
# Prove the operation interfaces are the intended variance, rather than trusting names.
ops=parents['ops'];sc=verified['ops']['gamma0ImplicationCongruence'];assert len(sc['parameters'])==4 and not sc['guards']and not sc['disequalities']
a,aa,b,bb=[R(n,40)for n in range(41,45)]
assert import_(ops,sc['output'],zip(sc['parameters'],[a,aa,b,bb]))==I(I(aa,a),I(I(b,bb),I(I(a,b),I(aa,bb))))
identity=verified['ops']['gamma0Identity'];assert import_(ops,identity['output'],zip(identity['parameters'],[a]))==I(a,a)
def check_link(c):
 assert c['parent_pins']=={k:h for k,(p,h)in spec.items()};assert(c['old_gamma0_source_term'],c['actual_gamma0_source_term'])==(6617,10767)
 assert c['full_x0_sha256']==XP and c['whole_witness_sha256']==WP
 # Fail closed on malformed local terms, forward references, and unbound VAR.
 seen_terms=[];uniq=set()
 for i,t in enumerate(c['terms']):
  assert tuple(t)not in uniq;uniq.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;seen_terms.append(mk(*t))
  else:assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(j)is int and 0<=j<i for j in t[1:]);seen_terms.append(mk(t[0],seen_terms[t[1]],seen_terms[t[2]]))
 def loc(i):assert type(i)is int and 0<=i<len(seen_terms);return seen_terms[i]
 assert loc(c['definitions']['OldAlignedGamma0'])==A and loc(c['definitions']['ActualGamma0'])==B and loc(c['definitions']['OuterRenamedGamma0'])==middle
 done=[];calls=[];gens=[]
 for j,r in enumerate(c['proof']):
  kind=r['rule']
  if kind=='CALL':
   key=r['parent'];sc=verified[key][r['export']];assert not sc['guards'];actuals=[loc(i)for i in r['args']];assert len(actuals)==len(sc['parameters']);binding=list(zip(sc['parameters'],actuals))
   for u,v in sc['disequalities']:
    uu,vv=ts[import_(parents[key],u,binding)],ts[import_(parents[key],v,binding)];assert uu[0]==vv[0]=='NUM'and uu[1]!=vv[1]
   wanted=import_(parents[key],sc['output'],binding);calls.append((key,r['export']))
  elif kind=='MP':
   p,q=r['args'];assert type(p)is int and type(q)is int and 0<=p<j and 0<=q<j;ante,wanted=im(done[p]);assert ante==done[q]
  else:
   assert kind=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j;lab=loc(v);assert ts[lab][0]=='NUM';wanted=mk('Q',lab,done[p]);gens.append((j,ts[lab][1],p))
  assert loc(r['formula'])==wanted;done.append(wanted)
 assert c['endpoint']==len(done)-1 and done[c['endpoint']]==loc(c['output'])==I(A,B)
 return calls,gens
calls,gens=check_link(L);assert len(L['proof'])==90
assert ('well_param','actual9850ToOldWell26Support27')in calls and ('well_output','oldWell28Support29ToActual10037')in calls
assert ('filter','gamma0FilterToCanonicalAppsOldDomains')in calls and ('outer','oldAlignedGamma0ToOuterRenamedGamma0')in calls
assert set(k for k,n in calls)==set(spec)
# Every row is a closed theorem by induction: only replayed closed CALLs,
# MP from prior closed rows, and GEN of a prior closed row are permitted.
negative=[]
for mode in('wrong_parent','receipt_export','axiom','self_import','open_hyp','forward_MP','cyclic_GEN','wrong_GEN','false_endpoint','wrong_source','wrong_middle','wrong_Well_direction','wrong_domain_direction','missing_filter'):
 assert time.monotonic()-start<25;c=copy.deepcopy(L)
 if mode=='wrong_parent':c['parent_pins']['ops']='0'*64
 elif mode=='receipt_export':c['proof'][0]['export']='receipt_only'
 elif mode=='axiom':c['proof'][0]['rule']='AXIOM'
 elif mode=='self_import':c['proof'][0]['parent']='self'
 elif mode=='open_hyp':c['proof'][0]['rule']='HYP'
 elif mode=='forward_MP':next(r for r in c['proof']if r['rule']=='MP')['args'][0]=len(c['proof'])
 elif mode=='cyclic_GEN':
  j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='GEN');r['args'][1]=j
 elif mode=='wrong_GEN':
  r=next(r for r in c['proof']if r['rule']=='GEN');r['args'][0]=next(i for i,t in enumerate(c['terms'])if t==['NUM',1])
 elif mode=='false_endpoint':c['output']=next(i for i,t in enumerate(c['terms'])if t==['NUM',1])
 elif mode=='wrong_source':c['actual_gamma0_source_term']=11048
 elif mode=='wrong_middle':c['definitions']['OuterRenamedGamma0']=c['definitions']['OldAlignedGamma0']
 elif mode=='wrong_Well_direction':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='well_param')['export']='oldWell26Support27ToActual9850'
 elif mode=='wrong_domain_direction':
  r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='domains');r['export']=r['export'].replace('toActual','SWAP').replace('toFixed','toActual').replace('SWAP','toFixed')
 else:next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='filter')['export']='missing_filter_proof'
 try:check_link(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
 else:raise AssertionError(('accepted negative',mode))
for key,mode in[('filter','delete_guard'),('well_output','HYP'),('ops','self_MP')]:
 c=copy.deepcopy(parents[key]);s=c['templates'][-1]
 if mode=='delete_guard':del s['disequalities'][0]
 elif mode=='HYP':s['proof'][0]['rule']='HYP'
 else:
  # Congruence's proof, not the final identity export, contains a real MP.
  s=c['templates'][-2];j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 try:replay(c)
 except(AssertionError,KeyError,IndexError,ValueError):negative.append(key+'_'+mode)
 else:raise AssertionError((key,mode))
assert time.monotonic()-start<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_GAMMA0_ASSEMBLY_PASS_LEAF_REVIEWS_PENDING','linked_sha256':LP,'parent_pins':{k:h for k,(p,h)in spec.items()},'parent_replay':parent_summary,'rows':len(L['proof']),'local_terms':len(L['terms']),'CALL_count':len(calls),'GEN_count':len(gens),'GEN_rows_binders_dependencies':gens,'old_source_root':6617,'old_P0_root':O['definitions']['P0_bound11'],'actual_source_root':10767,'actual_P0_root':11484,'actual_P_root':11490,'complete_old_and_actual_Gamma0_definitions_reconstructed':True,'free_labels':sorted(fv(A)),'negative_controls':negative,'seconds':time.monotonic()-start,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Complete finite closed native linked forward Gamma0 conversion from safe locally aligned old6617 to literal10767. Final requested acceptance remains conditional on independent filter83ff and output-Well ef438 leaf reviews. No full P0/P/U/C2/kernel claim.'}
with(H/'complete-gamma0-linked-independent-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
