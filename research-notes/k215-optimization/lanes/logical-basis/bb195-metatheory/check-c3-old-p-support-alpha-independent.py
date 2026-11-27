"""Independent literal C3 support-alpha source walk and finite native replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';QM=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
WP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44';CP='c7c6d53bded9484ab0ae9fbe4643bf8812906551eaba60790662ddb55d467953';LP='a187c2d611a8b781f6bf42b0be449b00c3047ddff265b3165cfa5f5688149e4a';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
w=load(K/'native-c3-whole-witness-coordinate-certificate.json',WP);c=load(QM/'native-c3-cycle-p-outer-certificate.json',CP);C=load(K/'native-c3-old-p-support-alpha-certificate.json',LP);parent=load(K/'native-neighborhood-probe-change-certificate.json',PP)
def indexops(cert):
 tt=cert['terms'];F=tt.index(['NUM',1])
 def imp(j):assert tt[j][0]=='I';return tt[j][1:]
 def both(j):a,f=imp(j);assert f==F;a,b=imp(a);b,f=imp(b);assert f==F;return a,b
 def ex(j,z):q,f=imp(j);assert f==F and tt[q][0]=='Q'and tt[tt[q][1]]==['NUM',z];b,f=imp(tt[q][2]);assert f==F;return b
 def allD(j,z):assert tt[j][0]=='Q'and tt[tt[j][1]]==['NUM',z];return imp(tt[j][2])
 return imp,both,ex,allD
wi,wb,we,wa=indexops(w);ci,cb,ce,ca=indexops(c)
r=next(s for s in w['templates']if s['name']=='c3_emptySourceHasTypedUInverseWitnessFixed');_,j=wi(r['output']);_,j=wb(we(j,23));typed,graphs=wb(we(j,24));_,j=wb(typed);_,j=wb(j);pold,_=wb(j);assert pold==7415
pc,ac=ci(c['templates'][-1]['output']);assert pc==8713==c['definitions']['OriginalP7415']and ac==c['definitions']['OuterAlignedOldP24_25']
_,j=wa(pold,17);_,j=wa(j,19);_,j=wi(j);_,p0old=wi(j);assert p0old==7385
_,j=ca(pc,17);_,j=ca(j,20);_,j=ci(j);_,p0cycle=ci(j);assert p0cycle==8707
def parse(cert,j):
 tt=cert['terms']
 @lru_cache(None)
 def go(i):
  t=tt[i]
  if t[0]=='NUM':assert t[1]==1;return('F',)
  if t[0]=='I':return('I',go(t[1]),go(t[2]))
  if t[0]=='R':assert all(tt[x][0]=='NUM'and type(tt[x][1])is int and tt[x][1]>0 for x in t[1:]);return('R',tt[t[1]][1],tt[t[2]][1])
  assert t[0]=='Q'and tt[t[1]][0]=='NUM'and tt[t[1]][1]>0;return('Q',tt[t[1]][1],go(t[2]))
 return go(j)
@lru_cache(None)
def fv(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 return fv(a[2])-{a[1]}
@lru_cache(None)
def labels(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return labels(a[1])|labels(a[2])
 return labels(a[2])|{a[1]}
captures=[]
@lru_cache(None)
def sub(a,x,y):
 if x==y or x not in fv(a):return a
 if a[0]=='R':return('R',*(y if z==x else z for z in a[1:]))
 if a[0]=='I':return('I',sub(a[1],x,y),sub(a[2],x,y))
 z,b=a[1:]
 if z==x:return a
 if z==y:
  fresh=max(labels(b)|{x,y})+1;captures.append([z,fresh]);b=sub(b,z,fresh);z=fresh
 return('Q',z,sub(b,x,y))
Original=parse(w,pold);Target=parse(c,pc);assert Original[:2]==('Q',17)and Original[2][0]=='I';d,q19=Original[2][1:];assert q19[:2]==('Q',19)
First=('Q',17,('I',d,('Q',20,sub(q19[2],19,20))));assert captures==[] and fv(Original)==fv(First)==fv(Target)=={1,23}
def fields(a,s):
 assert a[:2]==('Q',17)and a[2][0]=='I';dr,j=a[2][1:];assert j[:2]==('Q',s)and j[2][0]=='I';ds,j=j[2][1:];assert j[0]=='I';well,j=j[1:];assert j[0]=='I';subset,p0=j[1:];return dict(Drow=dr,Dsupport=ds,Well=well,Subset=subset,P0=p0)
o=fields(Original,19);f=fields(First,20);t=fields(Target,20)
Db=lambda r:('Q',2,('I',('R',1,2),('R',r,2)))
assert o['Drow']==f['Drow']==t['Drow']==Db(17)and o['Dsupport']==Db(19)and f['Dsupport']==t['Dsupport']==Db(20)
assert f['P0']==o['P0']==parse(w,p0old)and sub(o['P0'],19,20)==o['P0']and 19 not in fv(o['P0'])
assert t['P0']==parse(c,p0cycle)and f['P0']!=t['P0']and all(f[k]==t[k]for k in('Drow','Dsupport','Well','Subset'))
assert 20 not in fv(q19[2])and 20 in labels(o['P0'])
expected={'OldInverseC3P7415':Original,'SupportAlignedOldC3P17_20':First,'CyclePAntecedent8713':Target,'UnchangedOldP0':f['P0'],'CycleAntecedentP0':t['P0']}
p=H/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
def check(cert):
 assert time.monotonic()-START<25
 assert(cert['source_witness_sha256'],cert['cycle_outer_sha256'],cert['parent_certificate_sha256'])==(WP,CP,PP)
 assert(cert['source_P_term'],cert['cycle_antecedent_term'])==(7415,8713)
 assert cert['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert len(cert['templates'])==98 and cert['templates'][:97]==parent['templates']and cert['terms'][:len(parent['terms'])]==parent['terms']
 assert {k:parse(cert,j)for k,j in cert['definitions'].items()}==expected
 r=cert['templates'][-1];assert cert['roots']==[r['name']]==['oldC3POuterSupport19To20']and not r['parameters']and not r['guards']and parse(cert,r['output'])==('I',Original,First)
 assert len(r['proof'])==11937 and len(r['disequalities'])==62
 assert all(cert['terms'][a][0]==cert['terms'][b][0]=='NUM'and cert['terms'][a][1]!=cert['terms'][b][1]for a,b in r['disequalities'])
 result=replay(cert);assert not result[3].get('CODE_ALIAS_R00',0);return result
done,sz,dep,ct=check(C);root=C['templates'][-1];retracts=[j for j,r in enumerate(root['proof'])if r['rule']=='CALL'and r['args'][0]=='vacuityThroughRetract'];assert len(retracts)==8
negative=[]
def put(cert,a):
 tt=cert['terms'];idx={tuple(t):j for j,t in enumerate(tt)}
 def intern(t):
  if t not in idx:idx[t]=len(tt);tt.append(list(t))
  return idx[t]
 @lru_cache(None)
 def go(a):
  if a[0]=='F':return intern(('NUM',1))
  if a[0]=='R':return intern(('R',intern(('NUM',a[1])),intern(('NUM',a[2]))))
  if a[0]=='Q':return intern(('Q',intern(('NUM',a[1])),go(a[2])))
  return intern(('I',go(a[1]),go(a[2])))
 return go(a)
def reject(name,edit,native=False):
 bad=copy.deepcopy(C);edit(bad)
 try:replay(bad)if native else check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted corruption',name))
for j in(0,31,61):reject('missing representative guard '+str(j),lambda b,j=j:b['templates'][-1]['disequalities'].pop(j),True)
reject('open HYP',lambda b:b['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
def badmp(b):
 j=next(j for j,r in enumerate(b['templates'][-1]['proof'])if r['rule']=='MP');b['templates'][-1]['proof'][j]['args'][0]=j
reject('self MP',badmp,True)
def badgen(b):
 r=next(r for r in b['templates'][-1]['proof']if r['rule']=='GEN'and b['terms'][r['args'][0]]==['NUM',20]);r['args'][0]=b['terms'].index(['NUM',19])
reject('wrong GEN20',badgen,True)
reject('unpaid alpha rule',lambda b:b['templates'][-1]['proof'][0].__setitem__('rule','ALPHA'),True)
for name,a in [('unconditional aligned P',First),('full target overclaim',('I',Original,Target)),('reverse direction',('I',First,Original))]:reject(name,lambda b,a=a:b['templates'][-1].__setitem__('output',put(b,a)))
reject('P0 replaced by cycle body',lambda b:b['definitions'].__setitem__('UnchangedOldP0',b['definitions']['CycleAntecedentP0']))
reject('aligned body claimed target',lambda b:b['definitions'].__setitem__('SupportAlignedOldC3P17_20',b['definitions']['CyclePAntecedent8713']))
reject('wrong actual witness',lambda b:b.__setitem__('source_witness_sha256','0'*64))
reject('wrong cycle source',lambda b:b.__setitem__('cycle_outer_sha256','0'*64))
reject('changed generic parent',lambda b:b['templates'][0].__setitem__('output',put(b,('F',))))
assert len(negative)==15 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C3_OLD_P_SUPPORT_ALPHA_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_witness_sha256':WP,'cycle_outer_sha256':CP,'source_P':7415,'target_cycle_P':8713,'selected_alpha':[19,20],'outer':17,'free':[1,23],'first_step_captures':captures,'source_P0':7385,'target_cycle_P0':8707,'P0_unchanged':True,'four_outer_fields_match':True,'actual_retract_calls':len(retracts),'templates':len(done),'new_rows':11937,'guards':62,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Only actual old-C3 P to its support-aligned form. P0 conversion, full old-side P/C3/U and kernel proof remain separate.'}
raw=(json.dumps(report,indent=2)+'\n').encode();(H/'c3-old-p-support-alpha-independent-check.json').write_bytes(raw);print(raw.decode())
