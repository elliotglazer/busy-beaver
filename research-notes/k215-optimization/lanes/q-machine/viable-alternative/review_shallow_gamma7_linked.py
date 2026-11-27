"""Independent exact-source, diagonal-row reconstruction and linked Gamma7 audit."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
LP='a32db873b96579e1cc5d49272016f7423c0ca8b2f629d02fc022968ece942691';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
spec={'outer':(E/'native-c2-gamma7-outer-alpha-certificate.json','59a2ce59238a553d54cc9e2d5f25f88d8016e08fad7a9eb237129575afed3636'),'filter':(E/'native-c2-gamma7-filter-member-alpha-certificate.json','3218d3ac2033bdbc3aa48384049895f8178e5f8b1302c1014f682380af09269e'),'well_param':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),'well_output':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),'apps':(E/'native-c2-gamma0-shared-app-certificate.json','6a324cff301d9f8e5b3b0fcfba56d18e441a19b0521fe3ed9bed68c601d7c1ba'),'diagonal':(E/'native-c2-gamma7-diagonal-app-certificate.json','468a03196958f5b36102f515b00f50738013ad3a01349d9d910c7e3c2375b537'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
L=load(E/'native-c2-gamma7-linked-certificate.json',LP);X=load(K/'x0-full-definition-block-v1.json',XP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',WP);parents={k:load(p,h)for k,(p,h)in spec.items()};BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';P=load(K/'native-neighborhood-probe-change-certificate.json',BP)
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
oldgamma=import_(O,7015);assert nthconj(import_(O,7385),7)==oldgamma
A=rename_free(oldgamma,17,24);B=import_(X,11188);assert fv(A)==fv(B)=={1,24}
# Literal C2 output P and its P0, with its actual seventh conjunct.
j=import_(X,X['roots']['X0Constant_X17'])
for z in(19,20,21):_,j=ad(j,z)
for _ in range(5):_,j=im(j)
_,j=both(ex(j,22));_,j=both(ex(j,23));_,j=both(j);p,_=both(j);assert p==import_(X,11490)
for z in(24,25):_,p=ad(p,z)
_,p=im(p);_,p0=im(p);assert p0==import_(X,11484)and nthconj(p0,7)==B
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


def Filter(row,out,param):return All(6,All(7,Iff(App(out,6,7),And(App(row,6,7),App(param,7,7)))))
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


def hf(row,out,param,d):return ha(d,lambda x,dd:ha(dd,lambda y,ddd:Iff(happ(out,x,y,ddd),And(happ(row,x,y,ddd),happ(param,y,y,ddd)))))
expectednew=ha(7,lambda p,d:ha(d,lambda s,dd:I(hw(p,s,dd),he(dd,lambda out,ddd:he(ddd,lambda os,dddd:And(hw(out,os,dddd),hf(24,out,p,dddd)))))))
assert B==expectednew
assert import_(O,6983)==App(12,7,7)and import_(X,11156)==happ(26,31,31,13)
assert B!=import_(X,11148) and import_(X,11156)!=happ(26,30,30,13)
assert import_(L,L['definitions']['OldAlignedGamma7'])==A and import_(L,L['definitions']['OuterRenamedGamma7'])==middle and import_(L,L['definitions']['ActualGamma7'])==B
actualfilter=hf(24,28,26,11);matrix=Iff(happ(28,30,31,13),And(happ(24,30,31,13),happ(26,31,31,13)))
partial=All(30,All(31,Iff(App(28,30,31),And(App(24,30,31),App(26,31,31)))))
assert import_(L,L['definitions']['OldAlignedFilter'])==Filter(24,28,26)
assert import_(L,L['definitions']['MembersRenamedGamma7Filter'])==partial
assert import_(L,L['definitions']['ActualFilter'])==import_(X,11168)==actualfilter and import_(X,11164)==matrix
assert import_(O,6991)==Iff(App(22,6,7),And(App(17,6,7),App(12,7,7)))
assert rename_free(rename_free(rename_free(import_(O,6995),17,24),12,26),22,28)==Filter(24,28,26)
outer=parents['outer'];flt=parents['filter'];diag=parents['diagonal'];apps=parents['apps']
for c,n in((outer,'oldAlignedGamma7ToOuterRenamedGamma7'),(flt,'gamma7FilterToMembersRenamed')):
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and c['templates'][-1]['name']==n
 assert not c['templates'][-1]['parameters']and not c['templates'][-1]['guards']
 for u,v in c['templates'][-1]['disequalities']:assert c['terms'][u][0]==c['terms'][v][0]=='NUM'and c['terms'][u][1]!=c['terms'][v][1]
assert import_(outer,outer['templates'][-1]['output'])==I(A,middle)
assert import_(flt,flt['templates'][-1]['output'])==I(Filter(24,28,26),partial)
# Reconstruct every row of both diagonal schemas under the exact noninjective map.
assert diag['templates'][:97]==P['templates']and diag['terms'][:len(P['terms'])]==P['terms']and len(diag['templates'])==99
assert diag['reconstructed_source_sha256']==spec['apps'][1]and diag['reconstruction_numeric_map']=={'30':31}
assert diag['full_x0_sha256']==XP and diag['whole_witness_sha256']==WP
idx={tuple(t):i for i,t in enumerate(diag['terms'])};assert len(idx)==len(diag['terms'])
@lru_cache(None)
def mt(i):
 t=apps['terms'][i]
 if t[0]=='NUM':key=('NUM',31 if t[1]==30 else t[1])
 elif t[0]=='VAR':key=('VAR','gamma7App',t[2])if t[1]=='gamma0App'else tuple(t)
 else:assert t[0]in('R','E','I','Q');key=(t[0],mt(t[1]),mt(t[2]))
 return idx[key]
reconstructed_rows=0
for on,nn,actual in zip(('gamma0AppRowToCanonical','gamma0CanonicalAppToRow'),('gamma7DiagonalAppRowToCanonical','gamma7CanonicalDiagonalAppToRow'),diag['templates'][97:]):
 old=next(s for s in apps['templates']if s['name']==on);new=copy.deepcopy(old);new['name']=nn;new['parameters']=[mt(i)for i in old['parameters']];new['output']=mt(old['output'])
 for key in('guards','disequalities'):new[key]=[[mt(a),mt(b)]for a,b in old[key]]
 for r in new['proof']:
  r['formula']=mt(r['formula']);a=r['args'];k=r['rule']
  if k=='CALL':r['args']=[a[0],[mt(j)for j in a[1]],a[2]]
  elif k=='MP':pass
  elif k=='GEN':r['args']=[mt(a[0]),a[1]]
  elif k=='R8':r['args']=[*[mt(j)for j in a[:4]],a[4]]
  else:assert k in('H1','H2','H3','H4','H5','H6','SYM','GATE_Q218');r['args']=[mt(j)for j in a]
 assert new==actual;reconstructed_rows+=len(new['proof'])
 row=new['parameters'][0];assert len(new['parameters'])==1 and not new['guards'];variable=[]
 for a,b in new['disequalities']:
  if row in(a,b):
   other=b if a==row else a;assert diag['terms'][other][0]=='NUM';variable.append(diag['terms'][other][1])
  else:assert diag['terms'][a][0]==diag['terms'][b][0]=='NUM'and diag['terms'][a][1]!=diag['terms'][b][1]
 assert set(variable)=={5,32}and len(new['disequalities'])==76
 d=import_(diag,new['output'],[(row,N(26))]);a,b=App(26,31,31),happ(26,31,31,13)
 assert d==(I(a,b)if on=='gamma0AppRowToCanonical'else I(b,a))
assert reconstructed_rows==12426 and diag['definitions']['members']==[31,31]
inst=diag['instances']['26'];assert inst['old_clause_app_term']==6983 and inst['actual_clause_app_term']==11156
assert import_(diag,inst['old'])==App(26,31,31)and import_(diag,inst['actual'])==import_(X,11156)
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
 assert c['parent_pins']=={k:h for k,(p,h)in spec.items()};assert(c['old_gamma7_source_term'],c['actual_gamma7_source_term'])==(7015,11188)
 assert c['full_x0_sha256']==XP and c['whole_witness_sha256']==WP
 # Fail closed on malformed local terms, forward references, and unbound VAR.
 seen_terms=[];uniq=set()
 for i,t in enumerate(c['terms']):
  assert tuple(t)not in uniq;uniq.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;seen_terms.append(mk(*t))
  else:assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(j)is int and 0<=j<i for j in t[1:]);seen_terms.append(mk(t[0],seen_terms[t[1]],seen_terms[t[2]]))
 def loc(i):assert type(i)is int and 0<=i<len(seen_terms);return seen_terms[i]
 assert loc(c['definitions']['OldAlignedGamma7'])==A and loc(c['definitions']['ActualGamma7'])==B and loc(c['definitions']['OuterRenamedGamma7'])==middle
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


calls,gens=check_link(L);assert len(L['proof'])==128 and set(k for k,n in calls)==set(spec)
for need in [('outer','oldAlignedGamma7ToOuterRenamedGamma7'),('filter','gamma7FilterToMembersRenamed'),('well_param','actual9850ToOldWell26Support27'),('well_output','oldWell28Support29ToActual10037'),('diagonal','gamma7DiagonalAppRowToCanonical'),('diagonal','gamma7CanonicalDiagonalAppToRow'),('apps','gamma0AppRowToCanonical'),('apps','gamma0CanonicalAppToRow')]:assert need in calls
# Closed CALL tests exercise the actual guard requirements in BOTH directions.
accepted_calls=[];rejected_calls=[]
for which in(97,98):
 for value in(26,30,5,32):
  assert time.monotonic()-start<25;c=copy.deepcopy(diag);terms=c['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
  def T(*t):
   if t not in ix:ix[t]=len(terms);terms.append(list(t))
   return ix[t]
  sc=c['templates'][which];row=sc['parameters'][0]
  @lru_cache(None)
  def inst(j):
   if j==row:return T('NUM',value)
   z=terms[j];return T(z[0],inst(z[1]),inst(z[2]))if z[0]in('R','E','I','Q')else j
  output=inst(sc['output']);ds=[[inst(a),inst(b)]for a,b in sc['disequalities']];ds=[p for p in ds if p[0]!=p[1]]
  c['templates'].append({'name':'independentDiagonalConsumer'+str(which)+'_'+str(value),'parameters':[],'guards':[],'disequalities':ds,'output':output,'proof':[{'rule':'CALL','args':[sc['name'],[T('NUM',value)],[]],'formula':output}],'endpoint':0})
  try:replay(c)
  except(AssertionError,KeyError,ValueError,IndexError):assert value in(5,32);rejected_calls.append((which,value))
  else:assert value in(26,30);accepted_calls.append((which,value))
negative=[]
for mode in('wrong_parent','unproved_export','HYP','self_import','forward_MP','cyclic_GEN','wrong_GEN','wrong_diagonal_direction','wrong_parameter_Well_direction','wrong_domain_direction','first_coordinate_clause','deep_PS_clause','wrong_partial'):
 c=copy.deepcopy(L)
 if mode=='wrong_parent':c['parent_pins']['diagonal']='0'*64
 elif mode=='unproved_export':c['proof'][0]['export']='unproved'
 elif mode=='HYP':c['proof'][0]['rule']='HYP'
 elif mode=='self_import':c['proof'][0]['parent']='self'
 elif mode=='forward_MP':next(r for r in c['proof']if r['rule']=='MP')['args'][0]=len(c['proof'])
 elif mode=='cyclic_GEN':
  j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='GEN');r['args'][1]=j
 elif mode=='wrong_GEN':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=next(i for i,t in enumerate(c['terms'])if t==['NUM',1])
 elif mode=='wrong_diagonal_direction':next(r for r in c['proof']if r['rule']=='CALL'and r['export']=='gamma7DiagonalAppRowToCanonical')['export']='gamma7CanonicalDiagonalAppToRow'
 elif mode=='wrong_parameter_Well_direction':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='well_param')['export']='oldWell26Support27ToActual9850'
 elif mode=='wrong_domain_direction':
  r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='domains');r['export']=r['export'].replace('toActual','SWAP').replace('toFixed','toActual').replace('SWAP','toFixed')
 elif mode=='first_coordinate_clause':c['actual_gamma7_source_term']=11148
 elif mode=='deep_PS_clause':c['actual_gamma7_source_term']=11934
 else:c['definitions']['OuterRenamedGamma7']=c['definitions']['OldAlignedGamma7']
 try:check_link(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(mode)
 else:raise AssertionError(('accepted negative',mode))
for key,mode in(('outer','guard'),('filter','guard'),('filter','HYP'),('diagonal','guard5'),('diagonal','guard32'),('diagonal','self_MP'),('diagonal','bad_GEN')):
 assert time.monotonic()-start<25;c=copy.deepcopy(parents[key]);sc=c['templates'][-1]
 if mode=='guard':sc['disequalities'].pop(0)
 elif mode=='HYP':sc['proof'][0]['rule']='HYP'
 elif mode.startswith('guard'):
  row=sc['parameters'][0];num=int(mode[5:]);sc['disequalities']=[p for p in sc['disequalities']if not(row in p and any(c['terms'][j]==['NUM',num]for j in p))]
 elif mode=='self_MP':
  j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
 else:next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=next(i for i,t in enumerate(c['terms'])if t==['NUM',1])
 try:replay(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(key+'_'+mode)
 else:raise AssertionError(('accepted native negative',key,mode))
assert time.monotonic()-start<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SHALLOW_FORWARD_GAMMA7_PASS','certificate_sha256':LP,'parent_pins':{k:h for k,(p,h)in spec.items()},'parent_replays':parent_summary,'source':{'old_P':7415,'old_P0':7385,'old_Gamma7':7015,'actual_P':11490,'actual_P0':11484,'actual_Gamma7':11188,'index':7,'old_diagonal':6983,'actual_diagonal':11156,'old_filter':6995,'actual_filter':11168},'rows':len(L['proof']),'local_terms':len(L['terms']),'CALL_count':len(calls),'GEN_rows_binders_dependencies':gens,'diagonal_reconstructed_rows':reconstructed_rows,'diagonal_variable_guards':[5,32],'closed_calls_accepted':accepted_calls,'closed_calls_rejected':rejected_calls,'negative_controls':negative,'free_labels':[1,24],'seconds':time.monotonic()-start,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact shallow forward second-coordinate diagonal Gamma7. No full P0/P/U/C2/X0, arbitrary relabeling inference, or kernel theorem.'}
with(H/'shallow-gamma7-linked-independent-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
