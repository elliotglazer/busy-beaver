"""Independent literal-source and native replay of shallow forward Gamma5."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,copy,ast,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
LP='3b3479b62d496c277258d19157f071986c900204a0199a33e486d35ab7bcc9e7';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
spec={'outer':(E/'native-c2-gamma5-outer-alpha-certificate.json','2ebd8ef69c215aa5fb4472a7a059e4ff864af5879b51d73012e05eb9e285331c'),'filter':(E/'native-c2-gamma5-filter-core-certificate.json','a10c8fccc68a1951781c10e0de0e00bc32fe0c8fa89515eb218084deb905f7c5'),'well_output':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
L=load(E/'native-c2-gamma5-linked-certificate.json',LP);X=load(K/'x0-full-definition-block-v1.json',XP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',WP);parents={k:load(p,h)for k,(p,h)in spec.items()}
assert L['parent_pins']=={k:h for k,(p,h)in spec.items()}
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

def nthconj(j,n):
 for _ in range(n):_,j=both(j)
 return both(j)[0]
oldgamma=import_(O,6875);assert nthconj(import_(O,7385),5)==oldgamma
A=rename_free(oldgamma,17,24);B=import_(X,11082);assert fv(A)==fv(B)=={1,24}
# Literal C2 output P and its P0, with its actual sixth conjunct.
j=import_(X,X['roots']['X0Constant_X17'])
for z in(19,20,21):_,j=ad(j,z)
for _ in range(5):_,j=im(j)
_,j=both(ex(j,22));_,j=both(ex(j,23));_,j=both(j);p,_=both(j);assert p==import_(X,11490)
for z in(24,25):_,p=ad(p,z)
_,p=im(p);_,p0=im(p);assert p0==import_(X,11484)and nthconj(p0,5)==B
wr=next(q for q in O['templates']if q['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
_,j=im(import_(O,wr['output']));_,j=both(ex(j,22));payload,_=both(ex(j,23));_,j=both(payload);_,j=both(j);oldp,_=both(j);assert oldp==import_(O,7415)
for z in(17,20):_,oldp=ad(oldp,z)
_,oldp=im(oldp);_,oldp0=im(oldp);assert oldp0==import_(O,7385)
D=lambda x:Q(2,I(R(1,2),R(x,2)));All=lambda x,a:Q(x,I(D(x),a));ExD=lambda x,a:Ex(x,And(D(x),a))
def Nb(x,y,p=100):return And(Q(p,Iff(R(x,p),R(y,p))),Q(p,Iff(R(p,x),R(p,y))))
def Sing(x,s):return All(10,Iff(R(s,10),Nb(10,x)))
def Double(x,y,s):return All(10,Iff(R(s,10),Or(Nb(10,x),Nb(10,y))))
def Pair(x,y,p):return ExD(8,ExD(9,And(Sing(x,8),And(Double(x,y,9),Double(8,9,p)))))
def App(row,x,y):return ExD(5,And(R(row,5),Pair(x,y,5)))
def Well(row,s):return All(5,All(6,All(7,I(And(R(row,5),Pair(6,7,5)),And(R(s,6),R(s,7))))))

def Filter(row,out,u,v):return All(6,All(7,Iff(App(out,6,7),And(App(row,6,7),Not(And(Nb(6,u),Nb(7,v)))))))
expectedold=All(28,All(29,ExD(22,ExD(23,And(Well(22,23),Filter(24,22,28,29))))))
assert A==expectedold
middle=All(26,All(27,ExD(28,ExD(29,And(Well(28,29),Filter(24,28,26,27))))))
def hd(x,d):q=19+d;return Q(q,I(R(1,q),R(x,q)))
def ha(d,fn):v=19+d;return Q(v,I(hd(v,d+1),fn(v,d+1)))
def he(d,fn):v=19+d;return Ex(v,And(hd(v,d+1),fn(v,d+1)))
def hs(x,s,d):return ha(d,lambda k,dd:Iff(R(s,k),Nb(k,x,4096)))
def hb(x,y,s,d):return ha(d,lambda k,dd:Iff(R(s,k),Or(Nb(k,x,4096),Nb(k,y,4096))))
def hp(x,y,p,d):return he(d,lambda s,dd:he(dd,lambda t,ddd:And(hs(x,s,ddd),And(hb(x,y,t,ddd),hb(s,t,p,ddd)))))
def happ(row,x,y,d):return he(d,lambda p,dd:And(R(row,p),hp(x,y,p,dd)))
def hw(row,s,d):return ha(d,lambda p,dd:ha(dd,lambda x,ddd:ha(ddd,lambda y,dddd:I(And(R(row,p),hp(x,y,p,dddd)),And(R(s,x),R(s,y))))))

def hf(row,out,u,v,d):
 def at_x(x,dd):
  def at_y(y,ddd):
   excluded=Not(And(Nb(x,u,4096),Nb(y,v,4096)))
   return Iff(happ(out,x,y,ddd),And(happ(row,x,y,ddd),excluded))
  return ha(dd,at_y)
 return ha(d,at_x)
expectednew=ha(7,lambda u,d:ha(d,lambda v,dd:he(dd,lambda out,ddd:he(ddd,lambda os,dddd:And(hw(out,os,dddd),hf(24,out,u,v,dddd))))))
assert B==expectednew
assert import_(L,L['definitions']['OldAlignedGamma5'])==A and import_(L,L['definitions']['OuterRenamedGamma5'])==middle and import_(L,L['definitions']['ActualGamma5'])==B
assert import_(L,L['definitions']['OldAlignedFilter'])==Filter(24,28,26,27)
actualfilter=hf(24,28,26,27,11);assert import_(L,L['definitions']['ActualFilter'])==import_(X,11063)==actualfilter
matrix=Iff(happ(28,30,31,13),And(happ(24,30,31,13),Not(And(Nb(30,26,4096),Nb(31,27,4096)))))
partial=All(30,All(31,matrix));assert import_(L,L['definitions']['CanonicalAppsOldDomains'])==partial
assert import_(X,11059)==matrix and import_(X,11051)==Not(And(Nb(30,26,4096),Nb(31,27,4096)))
assert import_(O,6844)==Not(And(Nb(6,28),Nb(7,29)))
# Exact new leaf interfaces; no alpha-equivalence or source substitutions are axioms.
outer=parents['outer'];flt=parents['filter'];os=outer['templates'][-1];fs=flt['templates'][-1]
assert os['name']=='oldAlignedGamma5ToOuterRenamedGamma5'and import_(outer,os['output'])==I(A,middle)
assert fs['name']=='gamma5FilterToCanonicalAppsOldDomains'and import_(flt,fs['output'])==I(Filter(24,28,26,27),partial)
assert not os['parameters']and not os['guards']and not fs['parameters']and not fs['guards']
assert len(os['proof'])==6068 and len(fs['proof'])==4609 and len(os['disequalities'])==75 and len(fs['disequalities'])==121
for c,sc in((outer,os),(flt,fs)):
 for a,b in sc['disequalities']:
  u,v=c['terms'][a],c['terms'][b];assert u[0]==v[0]=='NUM'and u[1]!=v[1]
# The two parameter guards are object domains only. Output Well remains present.
du,j=ad(B,26);dv,j=ad(j,27);assert du==hd(26,8)and dv==hd(27,9)
dout,j=both(ex(j,28));ds,j=both(ex(j,29));w,j=both(j)
assert dout==hd(28,10)and ds==hd(29,11)and w==hw(28,29,11)and j==actualfilter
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
 assert c['parent_pins']=={k:h for k,(p,h)in spec.items()};assert(c['old_gamma5_source_term'],c['actual_gamma5_source_term'])==(6875,11082)
 assert c['full_x0_sha256']==XP and c['whole_witness_sha256']==WP
 # Fail closed on malformed local terms, forward references, and unbound VAR.
 seen_terms=[];uniq=set()
 for i,t in enumerate(c['terms']):
  assert tuple(t)not in uniq;uniq.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;seen_terms.append(mk(*t))
  else:assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(j)is int and 0<=j<i for j in t[1:]);seen_terms.append(mk(t[0],seen_terms[t[1]],seen_terms[t[2]]))
 def loc(i):assert type(i)is int and 0<=i<len(seen_terms);return seen_terms[i]
 assert loc(c['definitions']['OldAlignedGamma5'])==A and loc(c['definitions']['ActualGamma5'])==B and loc(c['definitions']['OuterRenamedGamma5'])==middle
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

calls,gens=check_link(L);assert len(L['proof'])==86
assert set(k for k,n in calls)==set(spec)
assert ('outer','oldAlignedGamma5ToOuterRenamedGamma5')in calls and ('filter','gamma5FilterToCanonicalAppsOldDomains')in calls and ('well_output','oldWell28Support29ToActual10037')in calls
assert not any(k=='well_param'for k,n in calls)
negative=[]
for mode in('wrong_parent','receipt_export','axiom','self_import','HYP','forward_MP','cyclic_GEN','wrong_GEN','false_endpoint','wrong_source','wrong_middle','wrong_domain_direction','missing_filter','deep_PS_target','diagonal_clause'):
 assert time.monotonic()-start<25;c=copy.deepcopy(L)
 if mode=='wrong_parent':c['parent_pins']['ops']='0'*64
 elif mode=='receipt_export':c['proof'][0]['export']='receipt_only'
 elif mode=='axiom':c['proof'][0]['rule']='AXIOM'
 elif mode=='self_import':c['proof'][0]['parent']='self'
 elif mode=='HYP':c['proof'][0]['rule']='HYP'
 elif mode=='forward_MP':next(r for r in c['proof']if r['rule']=='MP')['args'][0]=len(c['proof'])
 elif mode=='cyclic_GEN':
  j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='GEN');r['args'][1]=j
 elif mode=='wrong_GEN':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=next(i for i,t in enumerate(c['terms'])if t==['NUM',1])
 elif mode=='false_endpoint':c['output']=next(i for i,t in enumerate(c['terms'])if t==['NUM',1])
 elif mode=='wrong_source':c['old_gamma5_source_term']=6798
 elif mode=='wrong_middle':c['definitions']['OuterRenamedGamma5']=c['definitions']['OldAlignedGamma5']
 elif mode=='wrong_domain_direction':
  r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='domains');r['export']=r['export'].replace('toActual','SWAP').replace('toFixed','toActual').replace('SWAP','toFixed')
 elif mode=='missing_filter':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='filter')['export']='unproved_filter'
 elif mode=='deep_PS_target':c['actual_gamma5_source_term']=11828
 else:c['actual_gamma5_source_term']=11048
 try:check_link(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(mode)
 else:raise AssertionError(('accepted negative',mode))
for key,mode in(('outer','missing_guard'),('filter','missing_guard'),('outer','HYP'),('filter','bad_probe'),('filter','bad_App'),('filter','self_MP')):
 assert time.monotonic()-start<25;c=copy.deepcopy(parents[key]);sc=c['templates'][-1]
 if mode=='missing_guard':sc['disequalities'].pop(len(sc['disequalities'])//2)
 elif mode=='HYP':sc['proof'][0]['rule']='HYP'
 elif mode=='bad_probe':
  r=next(r for r in sc['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe100To4096');r['args'][0]='neighborhoodProbe4096To100'
 elif mode=='bad_App':
  r=next(r for r in sc['proof']if r['rule']=='CALL'and r['args'][0]=='gamma0AppRowToCanonical');r['args'][0]='gamma0CanonicalAppToRow'
 else:
  j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
 try:replay(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(key+'_'+mode)
 else:raise AssertionError(('accepted native negative',key,mode))
assert time.monotonic()-start<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SHALLOW_FORWARD_GAMMA5_PASS','certificate_sha256':LP,'parent_pins':{k:h for k,(p,h)in spec.items()},'parent_replays':parent_summary,'rows':len(L['proof']),'local_terms':len(L['terms']),'CALL_count':len(calls),'GEN_rows_binders_dependencies':gens,'source':{'old_P':7415,'old_P0':7385,'old_Gamma5':6875,'actual_P':11490,'actual_P0':11484,'actual_Gamma5':11082,'clause_index':5,'old_exclusion':6844,'actual_exclusion':11051,'actual_filter':11063},'free_labels':[1,24],'full_definitions_reconstructed':True,'only_object_parameter_guards':True,'negative_controls':negative,'seconds':time.monotonic()-start,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact shallow forward old6875 safely aligned free17->24 to literal11082. No deeper reverse PS11828, whole P0/P/U/C2/X0, or kernel claim.'}
with(H/'shallow-gamma5-linked-independent-check-v2.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
