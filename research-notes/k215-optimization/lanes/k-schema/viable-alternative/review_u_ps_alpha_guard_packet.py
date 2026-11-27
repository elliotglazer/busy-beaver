"""Independent deep PS alpha/guard review. Never executes a producer."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';QDIR=W/'lanes/q-machine/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
CP='60738a3a3e91f34fd88ff5469b4e3f8fb07b98b91508cd918a010021db857e73';LP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
C=load(E/'native-u-ps-alpha-guard-packet.json',CP);L=load(QDIR/'native-old-u-four-outer-linked-certificate.json',LP);O=load(H/'native-c2-whole-witness-coordinate-certificate.json',OP);S=load(H/'x0-full-definition-block-v1.json',SP);P=load(H/'native-neighborhood-probe-change-certificate.json',BP)
P95=load(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36')
PINS={'outer':'ace9325f41f6e80a8a3e1d5ab390a7fd94f5c2231a6bac4d60beebae04eae6a2','subset':'b33cf0995286fa97dfa4d4dbea87e94be35fd0a975b92a486c8216d8da296637','well':'1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597','domains':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'}
files={'outer':E/'native-u-ps-whole-p-outer-reverse-certificate.json','subset':E/'native-u-ps-subset-forward-certificate.json','well':E/'native-c2-shared-well26support27-v2-certificate.json','domains':QDIR/'native-domain-probe-schema-certificate.json'}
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
# Recover the exact old PS from the paid outer-U conclusion, not raw7436.
_,u=arrow(il(L['output']));assert u==il(L['definitions']['OuterAlignedOldU'])
for z in(24,25):_,u=allD(u,z)
_,u=arrow(u);oldps,_=arrow(u);assert oldps==il(1163)==sub(io(7436),40,24) and fv(oldps)=={1,24}
rawfields=pfields(io(7436),(17,20));assert rawfields[3]==io(7430) and rawfields[4]==io(7385)
# Recompute the paid two-step internal alpha target independently.
assert T[oldps][:2]==('Q',num(17));first=Q(26,sub(T[oldps][2],17,26));d,inner=arrow(T[first][2]);assert T[inner][:2]==('Q',num(20))
aligned=Q(26,I(d,Q(27,sub(T[inner][2],20,27))))
of=pfields(aligned,(26,27));actual=isrc(12236);nf=pfields(actual,(26,27))
assert of[4]==sub(io(7385),17,26) and sub(of[4],20,27)==of[4] and nf[4]==isrc(12230)
assert fv(first)==fv(aligned)==fv(actual)=={1,24};assert [26,101,17,26]in changes
assert of[3]==sub(sub(io(7430),40,24),17,26) and nf[3]==isrc(11495) and nf[2]==isrc(9850)
assert fv(of[3])==fv(nf[3])=={1,24,26}
# Check that actualPS is the universal antecedent of actual U13199.
u=isrc(13199)
for z in(24,25):_,u=allD(u,z)
_,u=arrow(u);ps,_=arrow(u);assert ps==actual
outer=parents['outer'];oc=ips['outer'];assert {k:oc(j)for k,j in outer['definitions'].items()}=={'AlignedOldPS1163':oldps,'FirstOuter26P':first,'MatrixAlignedOldPS26_27':aligned,'CommonCaptureSafeP0':of[4]}
assert outer['outer_U_sha256']==LP and outer['whole_witness_sha256']==OP
subset=parents['subset'];si=ips['subset'];assert {k:si(j)for k,j in subset['definitions'].items()}=={'OldAlignedDeepPSSubset':of[3],'ActualDeepPSSubset':nf[3]}
assert subset['old_subset_source_term']==7430 and subset['actual_c2_source_term']==11495 and subset['actual_c2_p_source_term']==12236 and subset['definition_source_sha256']==SP
wanted={'paid_outer_reverse':I(aligned,oldps),'domain26_forward':I(of[0],nf[0]),'domain27_forward':I(of[1],nf[1]),'well_forward':I(of[2],nf[2]),'subset_forward':I(of[3],nf[3])}
expected_defs={'ExactUAlignedOldPS1163':oldps,'MatrixAlignedOldPS26_27':aligned,'ActualPS12236':actual,'old_guard_fields':of,'actual_guard_fields':nf}
verified={};stats={}
for alias,p in parents.items():
 assert time.monotonic()-START<25
 prefix=P95 if alias=='domains'else P;pn=len(prefix['templates'])
 assert p['templates'][:pn]==prefix['templates'] and p['terms'][:len(prefix['terms'])]==prefix['terms']
 assert not any(r['rule']in('HYP','SUBST','ALPHA','GATE','CODE_ALIAS_R00')for s in p['templates']for r in s['proof'])
 verified[alias],sz,depth,counts=replay(p)
 stats[alias]={'templates':len(verified[alias]),'new_rows':sum(len(s['proof'])for s in p['templates'][pn:]),'new_guard_counts':[len(s['disequalities'])for s in p['templates'][pn:]]}
 if alias in('outer','subset'):
  sc=p['templates'][-1];assert not sc['parameters']and not sc['guards']
  for a,b in sc['disequalities']:
   x,y=p['terms'][a],p['terms'][b];assert x[0]==y[0]=='NUM'and type(x[1])is type(y[1])is int and x[1]!=y[1]
  assert ips[alias](sc['output'])==wanted['paid_outer_reverse'if alias=='outer'else'subset_forward']

def call(alias,name,args,c):
 s=verified[alias][name];p=parents[alias];ci=imp(c);assert len(args)==len(s['parameters'])and not s['guards'];binding=dict(zip(s['parameters'],[ci(j)for j in args]))
 @lru_cache(None)
 def inst(j):
  if j in binding:return binding[j]
  t=p['terms'][j]
  if t[0]=='NUM':return num(t[1])
  assert t[0]in('I','R','Q','E');return term(t[0],inst(t[1]),inst(t[2]))
 for a,b in s['disequalities']:
  x,y=T[inst(a)],T[inst(b)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return inst(s['output'])
def check(c):
 assert c['parent_pins']==PINS and c['format']=='deep-ps-closed-alpha-guard-leaves-v1'
 ci=imp(c);defs={k:[ci(j)for j in v]if isinstance(v,list)else ci(v)for k,v in c['definitions'].items()};assert defs==expected_defs
 assert c['pending_P0_interface']=={'actual_source_term':12230,'old_common_formula':c['definitions']['old_guard_fields'][-1],'direction':'actual_to_old','proof_export':None}
 assert c['exports']=={'paid_outer_reverse':0,'domain26_forward':1,'domain27_forward':2,'well_forward':3,'subset_forward':4}and len(c['proof'])==5
 for key,row in c['exports'].items():
  r=c['proof'][row];assert r['rule']=='CALL'and r['args']==[];assert call(r['parent'],r['export'],r['args'],c)==ci(r['formula'])==wanted[key]
 return True
assert check(C)
negative=[]
def bad(name,edit,native=None):
 c=copy.deepcopy(parents[native]if native else C);edit(c)
 try:(replay if native else check)(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted',name))
bad('invented P0 export',lambda c:c['exports'].__setitem__('P0',4))
bad('P0 proof field filled',lambda c:c['pending_P0_interface'].__setitem__('proof_export',0))
bad('P0 direction reversed',lambda c:c['pending_P0_interface'].__setitem__('direction','old_to_actual'))
bad('whole PS claimed',lambda c:c['exports'].__setitem__('full_PS',0))
bad('wrong P0 source',lambda c:c['pending_P0_interface'].__setitem__('actual_source_term',11484))
bad('wrong source occurrence',lambda c:c['definitions'].__setitem__('ExactUAlignedOldPS1163',c['definitions']['ActualPS12236']))
bad('wrong subset source',lambda c:c['definitions']['old_guard_fields'].__setitem__(3,c['definitions']['actual_guard_fields'][3]))
bad('new native axiom',lambda c:c['proof'][0].__setitem__('rule','AXIOM'))
bad('wrong Well export',lambda c:c['proof'][3].__setitem__('export','actual9850ToOldWell26Support27'))
bad('wrong domain export',lambda c:c['proof'][1].__setitem__('export','domain27_toActual'))
bad('wrong packet formula',lambda c:c['proof'][4].__setitem__('formula',c['proof'][3]['formula']))
bad('false parent pin',lambda c:c['parent_pins'].__setitem__('outer','0'*64))
for a in('outer','subset'):
 for ix in(0,len(parents[a]['templates'][-1]['disequalities'])//2,len(parents[a]['templates'][-1]['disequalities'])-1):bad(a+' missing guard '+str(ix),lambda c,ix=ix:c['templates'][-1]['disequalities'].pop(ix),a)
 bad(a+' open hypothesis',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),a)
 def gen(c):
  s=c['templates'][-1];next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 bad(a+' GEN future',gen,a)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_DEEP_PS_ALPHA_GUARD_PACKET_PASS','packet_sha256':CP,'note_sha256':hashlib.sha256((E/'native-u-ps-alpha-guard-proof.txt').read_bytes()).hexdigest(),'parent_pins':PINS,'libraries':stats,'source_old_U_link_sha256':LP,'source_old_raw_PS':7436,'source_paid_PS':1163,'source_actual_PS':12236,'actual_P0':12230,'capture_events':changes,'exports':list(wanted),'negative_controls':negative,'seconds':time.monotonic()-START,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Five actual closed alpha/guard leaves only. No P0 implication, complete PS, U, X0 or kernel claim.'}
p=H/'u-ps-alpha-guard-independent-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
