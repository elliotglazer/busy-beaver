"""Independent bounded PT Gamma6 source, diagonal reconstruction and native link audit."""
import check_c1_gamma5_independent as a
import check_c1_gamma7_independent as b
import check_forward_pt_gamma5_independent as c5
from check_c1_gamma5_independent import *
M=ROOT/'lanes/logical-basis/bb195-metatheory'
def main():
 replay=load_native_reader()
 spec={
 'outer':(E/'native-u-output-pt-gamma6-outer-member-certificate.json','0e57dc557b284e0beea3b1e08e14d348125e9b63a2e0f0d18e1306a49564a049'),
 'app':(M/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),
 'diag':(E/'native-u-output-pt-gamma6-diagonal-app-certificate.json','b8dc979b40c3b6cf083ed2c682431db77f74402ba55a04c5fb722424c47c7796'),
 'well_param':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),
 'well_output':(Q/'native-u-output-pt-gamma0-well-certificate.json','bf918273fd4d117c013efc1febcbe45afb4e4e30b6dfcdf2422bc48e1000ab1f'),
 'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
 C={k:read(*v)for k,v in spec.items()};V={};stats={}
 for k,c in C.items():
  assert len(c['terms'])<50000 and not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for sc in c['templates']for r in sc['proof'])
  done,_,_,_=replay(c);V[k]=done;stats[k]={'templates':len(done),'terms':len(c['terms']),'native_rows':sum(len(s['proof'])for s in c['templates'])};assert time.monotonic()-START<25
 link=read(E/'native-u-output-pt-gamma6-linked-certificate.json','8f5fbc3e4265abdf62db4e0c67a5ba133f5ff009928622f37fc2a190692aaf11')
 src=read(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f');wit=read(H/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad');U=read(Q/'native-old-u-four-outer-linked-certificate.json','d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535');intake=read(M/'forward-output-pt-exact-intake.json','0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af')
 op=c5.pfields(decode(U,1214));np=c5.pfields(decode(src,13164));assert op['labels']==[17,20]and np['labels']==[28,29]and op['P0']==decode(wit,7385)and np['P0']==decode(src,13158)
 assert decode(U,1214)==decode(U,U['definitions']['AlignedOldPT'])==subst(decode(wit,7457),42,26)
 events=[]
 @lru_cache(None)
 def capsub(j,x,y):
  z=T[j]
  if z[0]=='NUM':assert j==F;return j
  if z[0]=='R':return R(*(y if num(t)==x else num(t)for t in z[1:]))
  if z[0]=='I':return I(capsub(z[1],x,y),capsub(z[2],x,y))
  v=num(z[1]);body=z[2]
  if v==x or x not in fv(body):return j
  if v==y:
   fresh=max(c5.labs(body)|{x,y})+1;events.append([x,y,v,fresh]);body=subst(body,v,fresh);v=fresh
  return Qf(v,capsub(body,x,y))
 whole=capsub(op['P0'],17,28);old=clauses(whole)[6];new=np['Gamma'][6]
 assert whole==decode(intake,intake['roots']['old_common_P0'])and events==[[17,28,28,101]]
 assert old==subst(decode(wit,6941),17,28)==decode(intake,intake['clauses'][6]['old_common_conjunct'])
 assert new==decode(src,12822)==decode(intake,intake['clauses'][6]['actual_conjunct'])and fv(old)==fv(new)=={1,28}
 bef=b.fields7(old,(12,21,22,23,6,7));aft=b.fields7(new,(30,31,32,33,34,35))
 assert fv(bef['AppA'])=={1,12,6}and fv(aft['AppA'])=={1,30,34}
 assert bef['domains']==[D(x,2)for x in(12,21,22,23,6,7)]and aft['domains']==[D(x,x+1)for x in range(30,36)]
 moves=Counter();mapping={12:30,21:31,22:32,23:33}
 @lru_cache(None)
 def move(j):
  z=T[j]
  if z[0]in('NUM','R'):return j
  if z[0]=='I':return I(move(z[1]),move(z[2]))
  x=num(z[1]);body=z[2];y=mapping.get(x,x)
  if x!=y:assert y not in fv(body)-{x};moves[x]+=1;body=subst(body,x,y)
  return Qf(y,move(body))
 outer=move(old);assert moves=={x:1 for x in mapping};mf0=b.fields7(outer,(30,31,32,33,6,7));fil=mf0['Filter']
 assert num(T[fil][1])==6;fil1=Qf(34,subst(T[fil][2],6,34));d6,second=allD(fil1,34);_,_=allD(second,7);newfil=Qf(34,I(d6,Qf(35,subst(T[second][2],7,35))))
 @lru_cache(None)
 def replace(j):
  if j==fil:return newfil
  z=T[j]
  if z[0]in('NUM','R'):return j
  if z[0]=='I':return I(replace(z[1]),replace(z[2]))
  return Qf(num(z[1]),replace(z[2]))
 middle=replace(outer);mf=b.fields7(middle,(30,31,32,33,34,35));assert mf['WellA']==mf0['WellA']and mf['WellT']==mf0['WellT']
 for key,value in [('OriginalOldGamma6',old),('OuterMemberAlignedOldGamma6',middle),('ActualGamma6',new)]:assert decode(C['outer'],C['outer']['definitions'][key])==decode(link,link['definitions'][key])==value
 for k,ours in [('WellParam','WellA'),('WellOutput','WellT'),('Filter','Filter'),('AppOutput','AppT'),('AppSource','AppR'),('AppParameter','AppA')]:
  assert decode(C['outer'],C['outer']['definitions']['Aligned'+k])==mf[ours]and decode(C['outer'],C['outer']['definitions']['Actual'+k])==aft[ours]
 base=read(H/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c');diag=C['diag'];app=C['app']
 assert len(base['templates'])==97 and diag['templates'][:97]==app['templates'][:97]==base['templates']
 assert diag['terms'][:len(base['terms'])]==app['terms'][:len(base['terms'])]==base['terms']
 dp={tuple(t):i for i,t in enumerate(diag['terms'])}
 @lru_cache(None)
 def tr(j):
  z=app['terms'][j]
  if z[0]=='NUM':key=('NUM',34 if z[1]==35 else z[1])
  elif z[0]=='VAR':key=('VAR','outputPTGamma6DiagonalApp'if z[1]=='uPSGamma8app'else z[1],z[2])
  else:key=(z[0],tr(z[1]),tr(z[2]))
  return dp[key]
 reconstructed=[]
 for idx in(97,98):
  s=copy.deepcopy(app['templates'][idx]);s['name']=diag['templates'][idx]['name'];s['parameters']=[tr(x)for x in s['parameters']];s['output']=tr(s['output'])
  for k in('guards','disequalities'):s[k]=[[tr(x),tr(y)]for x,y in s[k]]
  for r in s['proof']:
   r['formula']=tr(r['formula']);z=r['args'];kind=r['rule']
   if kind=='CALL':r['args']=[z[0],[tr(x)for x in z[1]],z[2]]
   elif kind=='MP':pass
   elif kind=='GEN':r['args']=[tr(z[0]),z[1]]
   elif kind=='R8':r['args']=[*[tr(x)for x in z[:4]],z[4]]
   else:r['args']=[tr(x)for x in z]
  assert s==diag['templates'][idx];row=s['parameters'][0];assert len(s['parameters'])==1 and not s['guards'];guards=[]
  for x,y in s['disequalities']:
   if row in(x,y):guards.append(diag['terms'][y if x==row else x][1])
   else:assert diag['terms'][x][0]==diag['terms'][y][0]=='NUM'and diag['terms'][x][1]!=diag['terms'][y][1]
  assert sorted(guards)==[5,36];reconstructed.append(len(s['proof']))
 def call(alias,name,args):
  s=V[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];bd=dict(zip(s['parameters'],args))
  for x,y in s['disequalities']:assert num(decode(C[alias],x,bd))!=num(decode(C[alias],y,bd))
  return decode(C[alias],s['output'],bd)
 assert call('well_param','actual10861ToOldWell30Support31',[])==I(aft['WellA'],mf['WellA'])and aft['WellA']==decode(src,10861)
 assert call('well_output','oldWell32Support33ToActual11618',[])==I(mf['WellT'],aft['WellT'])and aft['WellT']==decode(src,11618)
 for row,key in((28,'AppR'),(32,'AppT')):
  assert call('app','uPSGamma8AppOldToActual',[N(row)])==I(mf[key],aft[key])and call('app','uPSGamma8AppActualToOld',[N(row)])==I(aft[key],mf[key])
 assert call('diag','outputPTGamma6DiagonalAppRowToCanonical',[N(30)])==I(mf['AppA'],aft['AppA'])and call('diag','outputPTGamma6CanonicalDiagonalAppToRow',[N(30)])==I(aft['AppA'],mf['AppA'])
 ordinary=call('app','uPSGamma8AppOldToActual',[N(30)]);oa,ob=arr(ordinary)
 assert subst(oa,35,34)==mf['AppA']and subst(ob,35,34)==aft['AppA']and ordinary!=I(mf['AppA'],aft['AppA'])
 def check(c):
  assert c['parent_pins']=={k:v[1]for k,v in spec.items()}and c['source_P0_Gamma6']==[7385,6941,13158,12822]and c['whole_substitution']==[17,28]and c['paid_old_PT']==1214
  assert c['paid_outer_u_sha256']=='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'and c['full_x0_sha256']=='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'and c['whole_witness_sha256']=='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
  fs=[]
  for j,r in enumerate(c['proof']):
   if r['rule']=='CALL':result=call(r['parent'],r['export'],[decode(c,x)for x in r['args']])
   elif r['rule']=='MP':p,q=r['args'];assert 0<=p<j and 0<=q<j;x,y=arr(fs[p]);assert x==fs[q];result=y
   else:assert r['rule']=='GEN';x,p=r['args'];assert 0<=p<j;result=Qf(num(decode(c,x)),fs[p])
   assert result==decode(c,r['formula']);fs.append(result)
  assert c['endpoint']==len(fs)-1 and fs[-1]==decode(c,c['output'])==I(old,new)
 check(link);assert len(link['proof'])==124
 neg=[]
 def reject(name,fn,c,mut):
  d=copy.deepcopy(c);mut(d)
  try:fn(d)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(name)
  else:raise AssertionError(('mutation accepted',name))
 for idx in(97,98):
  for kind in('HYP','SUBST'):reject(f'diag{idx}_{kind}',replay,diag,lambda c:c['templates'][idx]['proof'][0].__setitem__('rule',kind))
  for forbidden in(5,36):
   def drop(c):
    s=c['templates'][idx];row=s['parameters'][0];j=next(j for j,(x,y)in enumerate(s['disequalities'])if row in(x,y)and c['terms'][y if x==row else x]==['NUM',forbidden]);s['disequalities'].pop(j)
   reject(f'diag{idx}_drop_guard{forbidden}',replay,diag,drop)
 for n in(0,1,30,34,35,100,4096):
  for name in diag['roots']:call('diag',name,[N(n)])
 for n in(5,36):
  for name in diag['roots']:
   try:call('diag',name,[N(n)])
   except AssertionError:neg.append(f'diag_{name}_forbidden{n}')
   else:raise AssertionError('forbidden row')
 for rule in('HYP','SUBST'):reject('outer_'+rule,replay,C['outer'],lambda c:c['templates'][-1]['proof'][0].__setitem__('rule',rule))
 reject('outer_drop_guard',replay,C['outer'],lambda c:c['templates'][-1]['disequalities'].pop())
 reject('wrong_P0',check,link,lambda c:c['source_P0_Gamma6'].__setitem__(1,6875))
 reject('wrong_PT',check,link,lambda c:c.__setitem__('paid_old_PT',1163))
 reject('wrong_substitution',check,link,lambda c:c.__setitem__('whole_substitution',[17,26]))
 reject('link_unproved_rule',check,link,lambda c:c['proof'][0].__setitem__('rule','SUBST'))
 mi=next(i for i,r in enumerate(link['proof'])if r['rule']=='MP');gi=next(i for i,r in enumerate(link['proof'])if r['rule']=='GEN')
 reject('self_MP',check,link,lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
 reject('future_GEN',check,link,lambda c:c['proof'][gi]['args'].__setitem__(1,len(c['proof'])))
 for name in diag['roots']:
  j=next(i for i,r in enumerate(link['proof'])if r.get('parent')=='diag'and r['export']==name)
  def ordinary_cast(c):c['proof'][j]['parent']='app';c['proof'][j]['export']='uPSGamma8AppOldToActual'
  reject('ordinary_as_diagonal_'+name,check,link,ordinary_cast)
 elapsed=time.monotonic()-START;assert elapsed<25 and len(T)<50000
 report={'status':'INDEPENDENT_FORWARD_OUTPUT_PT_GAMMA6_SOURCE_NATIVE_PASS','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_P0_Gamma6':[7385,6941,13158,12822],'whole_substitution':[17,28],'whole_capture_events':events,'free_labels':[1,28],'diagonal':[34,34],'diagonal_reconstructed_rows':reconstructed,'parents':stats,'link_rows':124,'link_GEN':sum(r['rule']=='GEN'for r in link['proof']),'negative_controls':neg,'seconds':elapsed,'endpoint_dag_terms':len(T),'pins':pins,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'helper_sha256':{Path(mod.__file__).name:hashlib.sha256(Path(mod.__file__).read_bytes()).hexdigest()for mod in(a,b,c5)},'scope':'One exact seventh common whole-substitution clause only; no noninjective substitution inference, whole PT/U or kernel claim.'}
 p=Path(__file__).with_name('forward-pt-gamma6-independent-check.json');p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps({'status':report['status'],'seconds':elapsed,'negatives':len(neg),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
if __name__=='__main__':main()
