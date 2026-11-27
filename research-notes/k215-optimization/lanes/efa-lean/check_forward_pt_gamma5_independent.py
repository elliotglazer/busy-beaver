"""Bounded independent exact forward output-PT Gamma5 review."""
import check_c1_gamma5_independent as a
from check_c1_gamma5_independent import *
M=ROOT/'lanes/logical-basis/bb195-metatheory'
@lru_cache(None)
def labs(x):
 z=T[x]
 if z[0]=='NUM':return frozenset([z[1]])
 return labs(z[1])|labs(z[2])
def pfields(x):
 labels=[]
 for _ in range(2):
  assert T[x][0]=='Q';labels.append(num(T[x][1]));_,x=arr(T[x][2])
 well,x=arr(x);subset,p0=arr(x)
 return dict(labels=labels,Well=well,Subset=subset,P0=p0,Gamma=clauses(p0))

def main():
 replay=load_native_reader()
 spec={
 'outer':(Q/'native-u-output-pt-gamma5-outer-certificate.json','7584af1746f007d8afd786be3a79c04b758e3baf98679e177c050ffa1fe2e0b9'),
 'well_output':(Q/'native-u-output-pt-gamma0-well-certificate.json','bf918273fd4d117c013efc1febcbe45afb4e4e30b6dfcdf2422bc48e1000ab1f'),
 'probes':(H/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'app':(M/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),
 'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
 C={k:read(*v)for k,v in spec.items()};V={};stats={}
 for k,c in C.items():
  assert len(c['terms'])<50000 and not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00')for sc in c['templates']for r in sc['proof'])
  done,_,_,_=replay(c);V[k]=done;stats[k]={'templates':len(done),'terms':len(c['terms']),'native_rows':sum(len(s['proof'])for s in c['templates'])};assert time.monotonic()-START<25
 link=read(Q/'native-u-output-pt-gamma5-forward-linked-certificate.json','1e1f3b5b4ba12f952d8db0b79b96283f0b5a0f13b10e903af0ccf662d8a67330')
 src=read(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
 wit=read(H/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
 U=read(Q/'native-old-u-four-outer-linked-certificate.json','d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535')
 intake=read(M/'forward-output-pt-exact-intake.json','0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af')
 op=pfields(decode(U,1214));np=pfields(decode(src,13164));assert op['labels']==[17,20] and np['labels']==[28,29]
 assert op['P0']==decode(wit,7385) and np['P0']==decode(src,13158) and np['Gamma'][5]==decode(src,12756)
 assert decode(U,U['definitions']['AlignedOldPT'])==decode(U,1214)==subst(decode(wit,7457),42,26)
 assert fv(decode(U,1214))==fv(decode(src,13164))=={1,26}
 # Recover the PT from the actual U consequent, not another P occurrence.
 j=decode(src,13199)
 for x in(24,25):_,j=allD(j,x)
 _,j=arr(j);ps,j=arr(j);assert ps==decode(src,12236)
 _,j=exD(j,26);_,j=exD(j,27);well,j=both(j);pt,union=both(j);assert pt==decode(src,13164)
 # Independent capture-safe substitution on the whole P0, with explicit event.
 events=[]
 @lru_cache(None)
 def capsub(j,x,y):
  z=T[j]
  if z[0]=='NUM':assert j==F;return j
  if z[0]=='R':return R(*(y if num(t)==x else num(t)for t in z[1:]))
  if z[0]=='I':return I(capsub(z[1],x,y),capsub(z[2],x,y))
  b=num(z[1]);body=z[2]
  if b==x or x not in fv(body):return j
  if b==y:
   fresh=max(labs(body)|{x,y,100})+1;events.append([x,y,b,fresh]);body=subst(body,b,fresh);b=fresh
  return Qf(b,capsub(body,x,y))
 whole=capsub(op['P0'],17,28);old=clauses(whole)[5];new=np['Gamma'][5]
 assert events==[[17,28,28,101]] and whole==decode(intake,intake['roots']['old_common_P0'])
 assert old==decode(intake,intake['clauses'][5]['old_common_conjunct']) and new==decode(intake,intake['clauses'][5]['actual_conjunct'])
 assert intake['whole_capture_events']==events and intake['clauses'][5]['capture_events']==events
 raw=decode(wit,6875);assert clauses(decode(wit,7385))[5]==raw and num(T[raw][1])==28 and num(T[old][1])==101
 @lru_cache(None)
 def naive(j):
  z=T[j]
  if z[0]=='NUM':return j
  if z[0]=='R':return R(*(28 if num(x)==17 else num(x)for x in z[1:]))
  if z[0]=='I':return I(naive(z[1]),naive(z[2]))
  return Qf(num(z[1]),naive(z[2]))
 assert naive(raw)!=old and fv(naive(raw))!={1,28} and fv(old)==fv(new)=={1,28}
 bef=fields(old,(101,29,22,23,6,7));aft=fields(new,(30,31,32,33,34,35))
 assert bef['NbA']==Nb(6,101,100) and bef['NbB']==Nb(7,29,100)
 assert aft['NbA']==Nb(34,30,4096) and aft['NbB']==Nb(35,31,4096)
 assert bef['domains']==[D(x,2)for x in(101,29,22,23,6,7)] and aft['domains']==[D(x,x+1)for x in range(30,36)]
 moves=Counter();mapping={101:30,29:31,22:32,23:33}
 @lru_cache(None)
 def move(j):
  z=T[j]
  if z[0]in('NUM','R'):return j
  if z[0]=='I':return I(move(z[1]),move(z[2]))
  x=num(z[1]);b=z[2];y=mapping.get(x,x)
  if x!=y:assert y not in fv(b)-{x};moves[x]+=1;b=subst(b,x,y)
  return Qf(y,move(b))
 outer=move(old);assert moves=={x:1 for x in mapping};mf0=fields(outer,(30,31,32,33,6,7));fil=mf0['Filter']
 assert num(T[fil][1])==6;f1=Qf(34,subst(T[fil][2],6,34));d6,second=allD(f1,34);d7,body=allD(second,7);newfil=Qf(34,I(d6,Qf(35,subst(T[second][2],7,35))))
 @lru_cache(None)
 def replace(j):
  if j==fil:return newfil
  z=T[j]
  if z[0]in('NUM','R'):return j
  if z[0]=='I':return I(replace(z[1]),replace(z[2]))
  return Qf(num(z[1]),replace(z[2]))
 middle=replace(outer);mf=fields(middle,(30,31,32,33,34,35));assert mf['WellT']==mf0['WellT']and {6,7}<=labs(mf['WellT'])
 assert [decode(C['outer'],C['outer']['definitions'][x])for x in('OriginalOutputPTGamma5At28','OuterMemberAlignedOldOutputGamma5')]==[old,middle]
 assert [decode(link,link['definitions'][x])for x in('OriginalOutputPTGamma5At28','OuterMemberAlignedOldOutputGamma5','ActualOutputPTGamma5_12756')]==[old,middle,new]
 def call(alias,name,args):
  s=V[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];binding=dict(zip(s['parameters'],args))
  for x,y in s.get('disequalities',[]):assert num(decode(C[alias],x,binding))!=num(decode(C[alias],y,binding))
  return decode(C[alias],s['output'],binding)
 assert call('well_output','oldWell32Support33ToActual11618',[])==I(mf['WellT'],aft['WellT']) and aft['WellT']==decode(src,11618)
 for row,key in((28,'AppR'),(32,'AppT')):
  assert call('app','uPSGamma8AppOldToActual',[N(row)])==I(mf[key],aft[key])
  assert call('app','uPSGamma8AppActualToOld',[N(row)])==I(aft[key],mf[key])
 for key,x,y in(('NbA',34,30),('NbB',35,31)):
  assert call('probes','neighborhoodProbe100To4096',[N(x),N(y)])==I(mf[key],aft[key])
  assert call('probes','neighborhoodProbe4096To100',[N(x),N(y)])==I(aft[key],mf[key])
 for s in C['app']['templates'][-2:]:
  assert len(s['parameters'])==1;var=s['parameters'][0];guards=[]
  for x,y in s['disequalities']:
   if var in(x,y):guards.append(C['app']['terms'][y if x==var else x][1])
   else:assert C['app']['terms'][x][0]==C['app']['terms'][y][0]=='NUM'and C['app']['terms'][x][1]!=C['app']['terms'][y][1]
  assert sorted(guards)==[5,36]
 def check(c):
  assert c['parent_pins']=={k:v[1]for k,v in spec.items()}
  assert c['source_pins']=={'full_x0':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','whole_witness':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad','paid_outer_U':'d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535','PT_intake':'0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af'}
  assert c['actual_PT_P0_Gamma5']==[13164,13158,12756]and c['old_P0_Gamma5']==[7385,6875]and c['paid_old_PT']==1214 and c['whole_substitution']==[17,28]and c['whole_capture_events']==events
  assert [decode(c,c['definitions'][x])for x in('OriginalOutputPTGamma5At28','OuterMemberAlignedOldOutputGamma5','ActualOutputPTGamma5_12756')]==[old,middle,new]
  fs=[]
  for j,r in enumerate(c['proof']):
   if r['rule']=='CALL':result=call(r['parent'],r['export'],[decode(c,x)for x in r['args']])
   elif r['rule']=='MP':
    p,q=r['args'];assert 0<=p<j and 0<=q<j;x,y=arr(fs[p]);assert x==fs[q];result=y
   else:assert r['rule']=='GEN';x,p=r['args'];assert 0<=p<j;result=Qf(num(decode(c,x)),fs[p])
   assert result==decode(c,r['formula']);fs.append(result)
  assert c['endpoint']==len(fs)-1 and fs[-1]==decode(c,c['output'])==I(old,new)
 check(link);assert len(link['proof'])==146
 neg=[]
 def reject(name,fn,c,mut):
  d=copy.deepcopy(c);mut(d)
  try:fn(d)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(name)
  else:raise AssertionError(('mutation accepted',name))
 for rule in('HYP','SUBST','CODE_ALIAS_R00'):reject('outer_'+rule,replay,C['outer'],lambda c:c['templates'][-1]['proof'][0].__setitem__('rule',rule))
 for g in(0,75,150):reject('outer_guard_'+str(g),replay,C['outer'],lambda c:c['templates'][-1]['disequalities'].pop(g))
 for badrow in(5,36):
  for name in C['app']['roots']:
   try:call('app',name,[N(badrow)])
   except AssertionError:neg.append(name+'_forbidden_'+str(badrow))
   else:raise AssertionError('bad App guard accepted')
 reject('wrong_paid_PT',check,link,lambda c:c.__setitem__('paid_old_PT',1163))
 reject('wrong_substitution',check,link,lambda c:c.__setitem__('whole_substitution',[17,26]))
 reject('lost_capture',check,link,lambda c:c.__setitem__('whole_capture_events',[]))
 reject('wrong_scope',check,link,lambda c:c.__setitem__('actual_PT_P0_Gamma5',[12236,12230,11524]))
 reject('wrong_pin',check,link,lambda c:c['parent_pins'].__setitem__('app','0'*64))
 for rule in('HYP','SUBST'):reject('link_'+rule,check,link,lambda c:c['proof'][0].__setitem__('rule',rule))
 mi=next(i for i,r in enumerate(link['proof'])if r['rule']=='MP');gi=next(i for i,r in enumerate(link['proof'])if r['rule']=='GEN');ni=next(i for i,r in enumerate(link['proof'])if r.get('parent')=='probes');wi=next(i for i,r in enumerate(link['proof'])if r.get('parent')=='well_output')
 reject('MP_self',check,link,lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
 reject('GEN_future',check,link,lambda c:c['proof'][gi]['args'].__setitem__(1,len(c['proof'])))
 reject('wrong_Well_direction',check,link,lambda c:c['proof'][wi].__setitem__('export','actual11618ToOldWell32Support33'))
 reject('wrong_Nb_argument',check,link,lambda c:c['proof'][ni]['args'].__setitem__(1,c['proof'][ni]['args'][0]))
 elapsed=time.monotonic()-START;assert elapsed<25 and len(T)<50000
 r={'status':'INDEPENDENT_FORWARD_OUTPUT_PT_GAMMA5_NATIVE_SOURCE_PASS','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Exact whole-substitution sixth clause only. No whole PT/U or kernel theorem.','exact_source':[7385,17,28,6875],'exact_target':[13164,13158,12756],'whole_capture_events':events,'paid_old_PT':1214,'free_labels':[1,28],'parents':stats,'link_rows':146,'link_GEN':sum(x['rule']=='GEN'for x in link['proof']),'negative_controls':neg,'endpoint_dag_terms':len(T),'seconds':elapsed,'pins':pins,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'helper_sha256':hashlib.sha256(Path(a.__file__).read_bytes()).hexdigest(),'cap_failed_authoring_rerun':False}
 p=Path(__file__).with_name('forward-pt-gamma5-independent-check.json');p.write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8');print(json.dumps({'status':r['status'],'seconds':elapsed,'negatives':len(neg),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
if __name__=='__main__':main()
