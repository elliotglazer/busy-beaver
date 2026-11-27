"""Independent bounded Gamma7 native reconstruction, source and linked audit."""
import check_c1_gamma5_independent as a
from check_c1_gamma5_independent import *

def fields7(x,vs):
 ar,asu,tr,tsu,u,v=vs;da,x=allD(x,ar);dsa,x=allD(x,asu);wa,x=arr(x);dt,x=exD(x,tr);dst,x=exD(x,tsu);wt,fil=both(x);du,x=allD(fil,u);dv,mat=allD(x,v);fw,bw=both(mat);at,rhs=arr(fw);assert arr(bw)==(rhs,at);rr,ra=both(rhs)
 return dict(domains=[da,dsa,dt,dst,du,dv],WellA=wa,WellT=wt,Filter=fil,Matrix=mat,AppT=at,AppR=rr,AppA=ra)

def main():
 replay=load_native_reader()
 spec={
 'outer':(H/'native-c1-gamma7-outer-certificate.json','1136ae06654eca87eea0afab30031f7e84b04f4a38b2a2b8fabd9cbdaed96f5c'),
 'app':(H/'native-c1-gamma0-app-certificate.json','c578f14bb45918671b36453a7ad3e1dc82dfa1b80375d502dc9376ae0480c541'),
 'diagonal':(H/'native-c1-gamma7-diagonal-app-certificate.json','5913c0e72bb6ba6dcdf285cc9a618c8331dd232471540727e67aeaa9a24aeb98'),
 'well_param':(H/'native-c1-gamma0-well_param-certificate.json','6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff'),
 'well_output':(H/'native-c1-gamma0-well_output-certificate.json','9d2190756f894105f5baa874c2d26050c7c8a7f65cecc487290bac35bf8c0bd8'),
 'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
 C={k:read(*v)for k,v in spec.items()};V={};stats={}
 for k,c in C.items():
  assert len(c['terms'])<=50000;done,_,_,_=replay(c);V[k]=done;stats[k]={'templates':len(done),'terms':len(c['terms']),'native_rows':sum(len(s['proof'])for s in c['templates'])};assert time.monotonic()-START<25
 whole=read(H/'native-c1-whole-p-both-outer-certificate.json','39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd')
 wit=read(H/'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86')
 src=read(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
 link=read(H/'native-c1-gamma7-linked-certificate.json','fd36467fe7b6d27a53a13ab94e9159e4e47ac7e511e620d931dd2f8bb022303b')
 old,new=decode(whole,9011),decode(src,6664)
 assert clauses(decode(whole,9149))[7]==old and clauses(decode(src,7073))[7]==new and fv(old)==fv(new)=={1,29}
 assert subst(clauses(decode(wit,7385))[7],17,29)==old
 before=fields7(old,(20,12,27,28,6,7));after=fields7(new,(31,32,33,34,35,36))
 assert 6 not in fv(before['AppA']) and 7 in fv(before['AppA']) and 35 not in fv(after['AppA']) and 36 in fv(after['AppA'])
 assert before['domains']==[D(x,2)for x in(20,12,27,28,6,7)] and after['domains']==[D(x,x+1)for x in range(31,37)]
 changes=Counter();mapping={20:31,12:32,27:33,28:34}
 @lru_cache(None)
 def move(x):
  z=T[x]
  if z[0]in('NUM','R'):return x
  if z[0]=='I':return I(move(z[1]),move(z[2]))
  b=num(z[1]);body=z[2];v=mapping.get(b,b)
  if b!=v:assert v not in fv(body)-{b};changes[b]+=1;body=subst(body,b,v)
  return Qf(v,move(body))
 outer=move(old);assert changes=={20:1,12:1,27:1,28:1};outerfields=fields7(outer,(31,32,33,34,6,7));fil=outerfields['Filter']
 d6,second=allD(fil,6);member1=Qf(35,subst(T[fil][2],6,35));newd6,second=allD(member1,35);d7,body=allD(second,7);newfil=Qf(35,I(newd6,Qf(36,subst(T[second][2],7,36))))
 @lru_cache(None)
 def replace(x):
  if x==fil:return newfil
  z=T[x]
  if z[0]in('NUM','R'):return x
  if z[0]=='I':return I(replace(z[1]),replace(z[2]))
  return Qf(num(z[1]),replace(z[2]))
 middle=replace(outer);mf=fields7(middle,(31,32,33,34,35,36));partial=Qf(35,I(D(35,2),Qf(36,I(D(36,2),after['Matrix']))))
 assert [decode(C['outer'],C['outer']['definitions'][k])for k in('Input','Output')]==[old,middle]
 assert [decode(link,link['definitions'][k])for k in('OldAlignedGamma7','OuterRenamedGamma7','ActualGamma7','OldAlignedFilter','CanonicalAppsOldDomains','ActualFilter')]==[old,middle,new,mf['Filter'],partial,after['Filter']]
 base=read(H/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c');diag=C['diagonal'];app=C['app']
 assert len(base['templates'])==97 and diag['templates'][:97]==app['templates'][:97]==base['templates']
 assert diag['terms'][:len(base['terms'])]==app['terms'][:len(base['terms'])]==base['terms']
 # Compare every transformed source row to the actual new native row, then
 # independently replayed above. No substitution inference rule is introduced.
 dp={tuple(t):i for i,t in enumerate(diag['terms'])}
 @lru_cache(None)
 def tr(j):
  z=app['terms'][j]
  if z[0]=='NUM':key=('NUM',36 if z[1]==35 else z[1])
  elif z[0]=='VAR':key=('VAR','c1Gamma7App',z[2])
  else:key=(z[0],tr(z[1]),tr(z[2]))
  return dp[key]
 rowcounts=[]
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
  assert s==diag['templates'][idx];assert len(s['parameters'])==1 and not s['guards'];row=s['parameters'][0];symbols=[]
  for x,y in s['disequalities']:
   if row in(x,y):symbols.append(diag['terms'][y if x==row else x][1])
   else:assert diag['terms'][x][0]==diag['terms'][y][0]=='NUM' and diag['terms'][x][1]!=diag['terms'][y][1]
  assert sorted(symbols)==[5,37];rowcounts.append(len(s['proof']))
 assert mf['AppA']==subst(decode(app,app['instances']['31']['old']),35,36)
 assert after['AppA']==subst(decode(app,app['instances']['31']['actual']),35,36)
 assert decode(diag,diag['instances']['31']['old'])==mf['AppA'] and decode(diag,diag['instances']['31']['actual'])==after['AppA']
 def call(alias,name,arguments):
  s=V[alias][name];assert len(arguments)==len(s['parameters'])and not s['guards'];binding=dict(zip(s['parameters'],arguments))
  for x,y in s.get('disequalities',[]):assert num(decode(C[alias],x,binding))!=num(decode(C[alias],y,binding))
  return decode(C[alias],s['output'],binding)
 assert call('diagonal','c1Gamma7DiagonalAppRowToCanonical',[N(31)])==I(mf['AppA'],after['AppA'])
 assert call('diagonal','c1Gamma7CanonicalDiagonalAppToRow',[N(31)])==I(after['AppA'],mf['AppA'])
 for row,key in((29,'AppR'),(33,'AppT')):
  assert call('app','c1Gamma0AppRowToCanonical',[N(row)])==I(mf[key],after[key])
  assert call('app','c1Gamma0CanonicalAppToRow',[N(row)])==I(after[key],mf[key])
 assert call('well_param','c1Gamma0CanonicalWell31_32ToOld',[])==I(after['WellA'],mf['WellA'])
 assert call('well_output','c1Gamma0OldWell33_34ToCanonical',[])==I(mf['WellT'],after['WellT'])
 def check_link(c):
  assert c['parent_pins']=={k:v[1]for k,v in spec.items()}
  assert c['source_terms']==dict(aligned_P0=9149,old_gamma7=9011,actual_P0=7073,actual_gamma7=6664)
  assert c['aligned_whole_p_sha256']==pins[str((H/'native-c1-whole-p-both-outer-certificate.json').relative_to(ROOT))]
  assert c['full_x0_sha256']==pins[str((H/'x0-full-definition-block-v1.json').relative_to(ROOT))]
  assert c['whole_witness_sha256']==pins[str((H/'native-c1-whole-witness-coordinate-certificate.json').relative_to(ROOT))]
  forms=[]
  for j,r in enumerate(c['proof']):
   if r['rule']=='CALL':result=call(r['parent'],r['export'],[decode(c,x)for x in r['args']])
   elif r['rule']=='MP':
    p,q=r['args'];assert 0<=p<j and 0<=q<j;x,y=arr(forms[p]);assert x==forms[q];result=y
   else:
    assert r['rule']=='GEN';x,p=r['args'];assert 0<=p<j;result=Qf(num(decode(c,x)),forms[p])
   assert result==decode(c,r['formula']);forms.append(result)
  assert c['endpoint']==len(forms)-1 and forms[-1]==decode(c,c['output'])==I(old,new)
 check_link(link);assert len(link['proof'])==124
 negative=[]
 def reject(name,fn,c,mut):
  bad=copy.deepcopy(c);mut(bad)
  try:fn(bad)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
  else:raise AssertionError(('mutation accepted',name))
 for idx in(97,98):
  for badrule in('HYP','SUBST'):
   reject(f'diag{idx}_{badrule}',replay,diag,lambda c:c['templates'][idx]['proof'][0].__setitem__('rule',badrule))
  for forbidden in(5,37):
   def removeguard(c):
    s=c['templates'][idx];row=s['parameters'][0];j=next(j for j,(x,y)in enumerate(s['disequalities'])if row in(x,y)and c['terms'][y if row==x else x]==['NUM',forbidden]);del s['disequalities'][j]
   reject(f'diag{idx}_missing_row_guard{forbidden}',replay,diag,removeguard)
 for n in(0,1,31,35,36,100,4096):
  for name in diag['roots']:call('diagonal',name,[N(n)])
 for n in(5,37):
  for name in diag['roots']:
   try:call('diagonal',name,[N(n)])
   except AssertionError:negative.append(f'diag_CALL_{name}_forbidden{n}')
   else:raise AssertionError('forbidden guard accepted')
 for kind in('HYP','SUBST'):
  reject('outer_'+kind,replay,C['outer'],lambda c:c['templates'][-1]['proof'][0].__setitem__('rule',kind))
 reject('outer_missing_guard',replay,C['outer'],lambda c:c['templates'][-1]['disequalities'].pop())
 reject('link_wrong_pin',check_link,link,lambda c:c['parent_pins'].__setitem__('diagonal','0'*64))
 reject('link_wrong_diagonal_clause',check_link,link,lambda c:c['source_terms'].__setitem__('actual_gamma7',6598))
 reject('link_invented_rule',check_link,link,lambda c:c['proof'][0].__setitem__('rule','AXIOM'))
 mi=next(i for i,r in enumerate(link['proof'])if r['rule']=='MP');gi=next(i for i,r in enumerate(link['proof'])if r['rule']=='GEN');di=next(i for i,r in enumerate(link['proof'])if r.get('parent')=='domains')
 reject('link_MP_self',check_link,link,lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
 reject('link_GEN_future',check_link,link,lambda c:c['proof'][gi]['args'].__setitem__(1,len(c['proof'])))
 reject('link_domain_collision',check_link,link,lambda c:c['proof'][di]['args'].__setitem__(1,c['proof'][di]['args'][0]))
 elapsed=time.monotonic()-START;assert elapsed<25 and len(T)<50000
 report=dict(status='INDEPENDENT_C1_GAMMA7_SOURCE_AND_NATIVE_PASS',utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),exact_endpoint=[9011,6664],free_labels=[1,29],diagonal_members=[36,36],reconstructed_rows=rowcounts,literal_prefix_templates=97,parents=stats,link_rows=124,link_GEN=sum(r['rule']=='GEN'for r in link['proof']),negative_controls=negative,endpoint_dag_terms=len(T),seconds=elapsed,pins=pins,checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),helper_sha256=hashlib.sha256(Path(a.__file__).read_bytes()).hexdigest(),scope='One Gamma7 closed clause implication only; no general noninjective substitution inference, full P/U/X0 or Lean theorem.')
 data=(json.dumps(report,indent=2)+'\n').encode();assert len(data)<cap;p=Path(__file__).with_name('c1-gamma7-independent-check.json');p.write_bytes(data);print(json.dumps({'status':report['status'],'seconds':elapsed,'negative_controls':len(negative),'sha256':hashlib.sha256(data).hexdigest()}))
if __name__=='__main__':main()
