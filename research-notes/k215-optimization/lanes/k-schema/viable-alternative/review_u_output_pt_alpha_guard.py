"""Independent forward output PT alpha/guard review. Never executes a producer."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';QDIR=W/'lanes/q-machine/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
CP='72a0ad10d9fc071108a945d18a0e263f789617e6b1d53d1a391e9c40a1b4ae4a';LP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
C=load(M/'native-u-output-pt-alpha-guard-packet.json',CP);L=load(QDIR/'native-old-u-four-outer-linked-certificate.json',LP);O=load(H/'native-c2-whole-witness-coordinate-certificate.json',OP);S=load(H/'x0-full-definition-block-v1.json',SP);P=load(H/'native-neighborhood-probe-change-certificate.json',BP)
P95=load(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36')
PINS={'outer':'0da303a9933526844833394b19cc7d927b6d8f488cfb1b7cb0272a143c6c3437','subset':'44f760859f0c894c5ea0b0e68a16a883b2e9953bfe2eba894d75b6b892cdba30','well':'f37aa694ff784cbae4f4fc118449f7c4b98da8e9f2d873d5e7dc82d9d9399b61','domains':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'}
files={'outer':M/'native-u-output-pt-outer-supplier-certificate.json','subset':M/'native-u-output-pt-subset-supplier-certificate.json','well':M/'native-u-output-pt-well-supplier-certificate.json','domains':QDIR/'native-domain-probe-schema-certificate.json'}
parents={a:load(p,PINS[a])for a,p in files.items()}
r=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(r.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(r)};exec(compile(r.read_text().split('SUBPIN=')[0],str(r),'exec'),env);replay=env['ns']['replay']
T=[];pool={}
def term(k,*a):
 z=(k,*a)
 if z not in pool:assert len(T)<50000;pool[z]=len(T);T.append(z)
 return pool[z]
def num(n):assert type(n)is int and n>=0;return term('NUM',n)
F=num(1);I=lambda a,b:term('I',a,b);Q=lambda x,b:term('Q',num(x),b)
def imp(c):
 @lru_cache(None)
 def go(j):
  t=c['terms'][j]
  if t[0]=='NUM':return num(t[1])
  assert t[0]in('I','R','Q','E');return term(t[0],go(t[1]),go(t[2]))
 return go
io,il,isrc,ic=map(imp,(O,L,S,C));ips={a:imp(p)for a,p in parents.items()}
def arrow(j):assert T[j][0]=='I';return T[j][1:]
def both(j):
 m,f=arrow(j);assert f==F;a,nb=arrow(m);b,f=arrow(nb);assert f==F;return a,b
def allD(j,x):assert T[j][:2]==('Q',num(x));return arrow(T[j][2])
def pfields(j,labels):
 d=[]
 for x in labels:a,j=allD(j,x);d.append(a)
 w,j=arrow(j);s,p0=arrow(j);return d+[w,s,p0]
@lru_cache(None)
def fv(j):
 t=T[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(T[k][1]for k in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 return fv(t[2])-{T[t[1]][1]}
@lru_cache(None)
def labels(j):
 t=T[j]
 if t[0]=='NUM':return frozenset()
 if t[0]=='R':return frozenset(T[k][1]for k in t[1:])
 if t[0]=='I':return labels(t[1])|labels(t[2])
 return labels(t[2])|{T[t[1]][1]}
changes=[]
@lru_cache(None)
def sub(j,x,y):
 if x==y or x not in fv(j):return j
 t=T[j]
 if t[0]=='R':return term('R',*(num(y if T[k][1]==x else T[k][1])for k in t[1:]))
 if t[0]=='I':return I(sub(t[1],x,y),sub(t[2],x,y))
 z=T[t[1]][1];b=t[2]
 if z==x:return j
 if z==y:
  w=max(labels(b)|{x,y})+1;changes.append([z,w,x,y]);return Q(w,sub(sub(b,z,w),x,y))
 return Q(z,sub(b,x,y))

def exD(j,x):
 q,f=arrow(j);assert f==F and T[q][:2]==('Q',num(x));b,f=arrow(T[q][2]);assert f==F;return both(b)
def outputPT(u):
 for z in(24,25):_,u=allD(u,z)
 _,u=arrow(u);_,u=arrow(u)
 _,u=exD(u,26);_,u=exD(u,27);_,u=both(u);pt,union=both(u);return pt,union
# Recover actual occurrences from complete paid-U and source-U bodies.
_,paidU=arrow(il(L['output']));assert paidU==il(L['definitions']['OuterAlignedOldU'])
oldpt,oldunion=outputPT(paidU);assert oldpt==il(1214)==il(L['definitions']['AlignedOldPT'])==sub(io(7457),42,26)
actual,actualunion=outputPT(isrc(13199));assert actual==isrc(13164)and actualunion==isrc(13175)
assert fv(oldpt)==fv(actual)=={1,26}
rawfields=pfields(io(7457),(17,20));assert rawfields[3]==io(7451)and rawfields[4]==io(7385)
assert T[oldpt][:2]==('Q',num(17));first=Q(28,sub(T[oldpt][2],17,28));d,inner=arrow(T[first][2]);assert T[inner][:2]==('Q',num(20))
aligned=Q(28,I(d,Q(29,sub(T[inner][2],20,29))))
of=pfields(aligned,(28,29));nf=pfields(actual,(28,29));common=sub(io(7385),17,28)
assert of[4]==common and sub(common,20,29)==common and nf[4]==isrc(13158)
assert fv(first)==fv(aligned)=={1,26}and fv(common)=={1,28}and [28,101,17,28]in changes
assert of[3]==sub(sub(io(7451),42,26),17,28)and nf[3]==isrc(12423)and nf[2]==isrc(10037)
assert nf[0]==isrc(594)and nf[1]==isrc(723)and fv(of[3])==fv(nf[3])=={1,26,28}
def clauses(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]
cls=clauses(common);assert T[cls[5]][:2]==('Q',num(101))
j=cls[10];_,j=allD(j,24);_,j=allD(j,25);_,j=arrow(j);assert T[j][:2]==('Q',num(26))
outer=parents['outer'];oc=ips['outer'];assert {k:oc(j)for k,j in outer['definitions'].items()}=={'ExactUAlignedOldPT1214':oldpt,'MatrixAlignedOldPT28_29':aligned,'FirstOuter28PT':first,'CommonCaptureSafeP0':common}
assert outer['paid_outer_U_sha256']==LP and outer['whole_witness_sha256']==OP and outer['full_x0_sha256']==SP
assert outer['paid_old_PT']==1214 and outer['raw_old_PT']==7457 and outer['actual_PT_P0']==[13164,13158]
subset=parents['subset'];si=ips['subset'];assert {k:si(j)for k,j in subset['definitions'].items()}=={'ActualOutputPTSubset12423':nf[3],'OldAlignedOutputPTSubset':of[3]}
well=parents['well'];wi=ips['well'];assert {k:wi(j)for k,j in well['definitions'].items()}=={'ActualWell10037':nf[2],'OldWell28Support29':of[2]}
IP='0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af';intake=load(M/'forward-output-pt-exact-intake.json',IP);ii=imp(intake)
assert ii(intake['roots']['proposed_outer_aligned_old_PT_UNPROVED'])==aligned and ii(intake['roots']['old_common_P0'])==common
wanted={'paid_outer_forward':I(oldpt,aligned),'domain28_reverse':I(nf[0],of[0]),'domain29_reverse':I(nf[1],of[1]),'well_reverse':I(nf[2],of[2]),'subset_reverse':I(nf[3],of[3])}
expected_defs={'ExactUAlignedOldPT1214':oldpt,'MatrixAlignedOldPT28_29':aligned,'ActualPT13164':actual,'old_guard_fields':of,'actual_guard_fields':nf}
verified={};stats={}
for alias,p in parents.items():
 assert time.monotonic()-START<25
 prefix=P95 if alias=='domains'else P;pn=len(prefix['templates']);assert p['templates'][:pn]==prefix['templates']and p['terms'][:len(prefix['terms'])]==prefix['terms']
 assert not any(r['rule']in('HYP','SUBST','ALPHA','GATE','CODE_ALIAS_R00')for s in p['templates']for r in s['proof'])
 verified[alias],sz,depth,counts=replay(p);stats[alias]={'templates':len(verified[alias]),'new_rows':sum(len(s['proof'])for s in p['templates'][pn:]),'new_guard_counts':[len(s['disequalities'])for s in p['templates'][pn:]]}
 if alias!='domains':
  sc=p['templates'][-1];assert not sc['parameters']and not sc['guards']
  for a,b in sc['disequalities']:
   x,y=p['terms'][a],p['terms'][b];assert x[0]==y[0]=='NUM'and type(x[1])is type(y[1])is int and x[1]!=y[1]
  key={'outer':'paid_outer_forward','subset':'subset_reverse','well':'well_reverse'}[alias];assert ips[alias](sc['output'])==wanted[key]
def call(alias,name,args,c):
 s=verified[alias][name];p=parents[alias];ci=imp(c);assert len(args)==len(s['parameters'])and not s['guards'];binding=dict(zip(s['parameters'],[ci(j)for j in args]))
 @lru_cache(None)
 def inst(j):
  if j in binding:return binding[j]
  a=p['terms'][j]
  if a[0]=='NUM':return num(a[1])
  assert a[0]in('I','R','Q','E');return term(a[0],inst(a[1]),inst(a[2]))
 for a,b in s['disequalities']:
  x,y=T[inst(a)],T[inst(b)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return inst(s['output'])
def check(c):
 assert c['parent_pins']==PINS and c['format']=='output-pt-closed-alpha-guard-leaves-v1'
 assert c['source_pins']=={'paid_outer_U':LP,'full_X0':SP,'intake':IP}
 ci=imp(c);defs={k:[ci(j)for j in v]if isinstance(v,list)else ci(v)for k,v in c['definitions'].items()};assert defs==expected_defs
 assert c['pending_P0_interface']=={'actual_source_term':13158,'old_common_formula':c['definitions']['old_guard_fields'][-1],'direction':'old_to_actual','proof_export':None}
 assert c['exports']=={'paid_outer_forward':0,'domain28_reverse':1,'domain29_reverse':2,'well_reverse':3,'subset_reverse':4}and len(c['proof'])==5
 for key,j in c['exports'].items():
  row=c['proof'][j];assert row['rule']=='CALL'and row['args']==[];assert call(row['parent'],row['export'],row['args'],c)==ci(row['formula'])==wanted[key]
 return True
assert check(C);negative=[]
def bad(name,edit,native=None):
 c=copy.deepcopy(parents[native]if native else C);edit(c)
 try:(replay if native else check)(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted',name))
bad('invented P0 export',lambda c:c['exports'].__setitem__('P0',4));bad('P0 proof field filled',lambda c:c['pending_P0_interface'].__setitem__('proof_export',0));bad('P0 direction reversed',lambda c:c['pending_P0_interface'].__setitem__('direction','actual_to_old'));bad('whole PT claimed',lambda c:c['exports'].__setitem__('whole_PT',0));bad('wrong P0 source',lambda c:c['pending_P0_interface'].__setitem__('actual_source_term',12230))
bad('wrong old occurrence',lambda c:c['definitions'].__setitem__('ExactUAlignedOldPT1214',c['definitions']['ActualPT13164']));bad('changed subset field',lambda c:c['definitions']['old_guard_fields'].__setitem__(3,c['definitions']['actual_guard_fields'][3]));bad('new axiom',lambda c:c['proof'][0].__setitem__('rule','AXIOM'));bad('wrong domain variance',lambda c:c['proof'][1].__setitem__('export','domain28_toActual'));bad('wrong support',lambda c:c['proof'][2].__setitem__('export','domain27_toFixed'));bad('wrong formula',lambda c:c['proof'][4].__setitem__('formula',c['proof'][3]['formula']));bad('false parent pin',lambda c:c['parent_pins'].__setitem__('outer','0'*64))
for alias in('outer','subset','well'):
 for j in(0,len(parents[alias]['templates'][-1]['disequalities'])//2,len(parents[alias]['templates'][-1]['disequalities'])-1):bad(alias+' missing guard '+str(j),lambda c,j=j:c['templates'][-1]['disequalities'].pop(j),alias)
 bad(alias+' open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),alias)
 def future(c):
  s=c['templates'][-1];next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 bad(alias+' GEN future',future,alias)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_OUTPUT_PT_ALPHA_GUARD_PASS_P0_EXPLICITLY_OPEN','packet_sha256':CP,'note_sha256':hashlib.sha256((M/'native-u-output-pt-alpha-guard-proof.txt').read_bytes()).hexdigest(),'parent_pins':PINS,'libraries':stats,'source_paid_U':LP,'raw_PT':7457,'paid_PT':1214,'actual_PT':13164,'actual_P0':13158,'capture_events':changes,'exports':list(wanted),'negative_controls':negative,'seconds':time.monotonic()-START,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Five actual closed leaves only. No P0 implication, whole PT, U, X0 or kernel result.'};out=H/'u-output-pt-alpha-guard-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
