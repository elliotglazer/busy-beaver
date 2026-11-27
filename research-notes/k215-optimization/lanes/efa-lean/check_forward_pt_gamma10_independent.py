"""Independent bounded exact forward output-PT Gamma10 source/native audit."""
import check_c1_gamma5_independent as a
import check_forward_pt_gamma5_independent as b
from check_c1_gamma5_independent import *
M=ROOT/'lanes/logical-basis/bb195-metatheory'
def fields10(a,vs):
 ar,asu,br,bsu,tr,tsu,x,y,z=vs
 da,a=allD(a,ar);dsa,a=allD(a,asu);wa,a=arr(a);db,a=allD(a,br);dsb,a=allD(a,bsu);wb,a=arr(a)
 dt,a=exD(a,tr);dst,a=exD(a,tsu);wt,fil=both(a);dx,a=allD(fil,x);dy,mat=allD(a,y);fw,bw=both(mat)
 at,rhs=arr(fw);assert arr(bw)==(rhs,at);rr,rest=both(rhs);nb,inner=both(rest);dz,pair=exD(inner,z);edgeA,edgeB=both(pair)
 return dict(domains=[da,dsa,db,dsb,dt,dst,dx,dy,dz],WellA=wa,WellB=wb,WellT=wt,Filter=fil,Matrix=mat,AppT=at,AppR=rr,Nb=nb,Inner=inner,EdgeA=edgeA,EdgeB=edgeB)
def main():
 replay=load_native_reader()
 spec={
 'outer':(M/'native-u-output-pt-gamma10-outer-certificate.json','b00cb8ed0bbc86c8050460e3e80f1f6b5e6d28e77da3d20b86b4ca92c5f00966'),
 'filter':(M/'native-u-output-pt-gamma10-filter-certificate.json','3f39f99f6793c07406ea2ad8742125ba15a1f475507ed60891d513be33d9c1ba'),
 'well_paramA':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),
 'well_paramB':(M/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),
 'well_output':(Q/'native-u-output-pt-gamma2-well-certificate.json','de0947cb5ab81d4a80014bcbaebaccaab4ac4e3d6be2a558d7b65689c7d2eb73'),
 'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'apps':(Q/'native-u-output-pt-gamma2-app-certificate.json','93b738d3d5cc04769ef52204ba2ebe2cf43068989dc55e5eecba688620b5916e'),
 'edge':(H/'native-u-output-pt-gamma9-inner-edge-app-certificate.json','a235949db1991e504c5082389b674a4fa638c51b28f24f0b94e7963a6a82eb58'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
 C={k:read(*v)for k,v in spec.items()};V={};stats={}
 for k,c in C.items():
  assert len(c['terms'])<50000 and not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for sc in c['templates']for r in sc['proof'])
  done,_,_,_=replay(c);V[k]=done;stats[k]={'templates':len(done),'terms':len(c['terms']),'native_rows':sum(len(s['proof'])for s in c['templates'])};assert time.monotonic()-START<25
 link=read(M/'native-u-output-pt-gamma10-linked-certificate.json','3c681b295734896db79d74851163083a91711a4cc487b125c3beff0bf2af461a')
 src=read(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
 wit=read(H/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
 U=read(Q/'native-old-u-four-outer-linked-certificate.json','d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535')
 intake=read(M/'forward-output-pt-exact-intake.json','0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af')
 base=read(H/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')
 op=b.pfields(decode(U,1214));np=b.pfields(decode(src,13164))
 assert op['labels']==[17,20]and np['labels']==[28,29]and op['P0']==decode(wit,7385)and np['P0']==decode(src,13158)
 assert decode(U,1214)==decode(U,U['definitions']['AlignedOldPT'])==subst(decode(wit,7457),42,26)
 j=decode(src,13199)
 for x in(24,25):_,j=allD(j,x)
 _,j=arr(j);ps,j=arr(j);assert ps==decode(src,12236)
 _,j=exD(j,26);_,j=exD(j,27);_,j=both(j);pt,_=both(j);assert pt==decode(src,13164)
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
   fresh=max(b.labs(body)|{x,y})+1;events.append([x,y,v,fresh]);body=subst(body,v,fresh);v=fresh
  return Qf(v,capsub(body,x,y))
 whole=capsub(op['P0'],17,28);old=clauses(whole)[10];new=np['Gamma'][10]
 assert whole==decode(intake,intake['roots']['old_common_P0'])and events==[[17,28,28,101]]
 whole_events=list(events)
 assert old==subst(decode(wit,7355),17,28)==decode(intake,2399)and new==decode(src,13128)
 assert old==decode(intake,intake['clauses'][10]['old_common_conjunct'])and new==decode(intake,intake['clauses'][10]['actual_conjunct'])
 assert fv(old)==fv(new)=={1,28}
 bef=fields10(old,(24,25,26,27,22,23,6,7,30));aft=fields10(new,(30,31,32,33,34,35,36,37,38))
 assert bef['domains']==[D(x,2)for x in(24,25,26,27,22,23,6,7,30)]and aft['domains']==[D(x,x+1)for x in range(30,39)]
 assert bef['Nb']==Nb(6,7,100)and aft['Nb']==Nb(36,37,4096)
 for row,key in((24,'EdgeA'),(26,'EdgeB')):assert fv(bef[key])=={1,row,6,30}
 for row,key in((30,'EdgeA'),(32,'EdgeB')):assert fv(aft[key])=={1,row,36,38}
 events.clear();mapping={24:30,25:31,26:32,27:33,22:34,23:35};moves=Counter()
 @lru_cache(None)
 def move(j):
  z=T[j]
  if z[0]in('NUM','R'):return j
  if z[0]=='I':return I(move(z[1]),move(z[2]))
  x=num(z[1]);body=z[2];y=mapping.get(x,x)
  if x!=y:assert y not in fv(body)-{x};moves[x]+=1;body=capsub(body,x,y)
  return Qf(y,move(body))
 middle=move(old);assert moves=={x:1 for x in mapping}and events==[[24,30,30,101]];local_events=list(events)
 mf=fields10(middle,(30,31,32,33,34,35,6,7,101));assert fv(middle)=={1,28}
 moves.clear();mapping={6:36,7:37,101:38};move.cache_clear();events.clear();fil=move(mf['Filter'])
 assert moves=={x:1 for x in mapping}and not events and fv(fil)=={1,28,30,32,34}
 @lru_cache(None)
 def replace(j):
  if j==mf['Filter']:return fil
  z=T[j]
  if z[0]in('NUM','R'):return j
  if z[0]=='I':return I(replace(z[1]),replace(z[2]))
  return Qf(num(z[1]),replace(z[2]))
 member=replace(middle);mm=fields10(member,(30,31,32,33,34,35,36,37,38))
 assert all(mm[k]==mf[k]for k in('WellA','WellB','WellT'))and mm['Filter']==fil
 defs={'OldAlignedGamma10':old,'OuterRenamedGamma10':middle,'ActualGamma10':new,'OldAlignedFilter':mf['Filter'],'CanonicalAppsOldDomains':fil,'ActualFilter':aft['Filter']}
 assert all(decode(link,link['definitions'][k])==v for k,v in defs.items())
 for alias,left,right in(('outer',old,middle),('filter',mf['Filter'],fil)):
  c=C[alias];assert c['templates'][:-1]==base['templates']and c['terms'][:len(base['terms'])]==base['terms']and len(c['templates'])==98
  assert c['parent_certificate_sha256']=='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
  s=c['templates'][-1];assert not s['parameters']and not s['guards']and decode(c,s['output'])==I(left,right)
  assert decode(c,c['definitions']['Input'])==left and decode(c,c['definitions']['Output'])==right
  assert c['source_clause_pair']==[2399,13128]
  for x,y in s['disequalities']:assert num(decode(c,x))!=num(decode(c,y))
 def call(alias,name,args):
  s=V[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];bd=dict(zip(s['parameters'],args))
  for x,y in s['disequalities']:assert num(decode(C[alias],x,bd))!=num(decode(C[alias],y,bd))
  return decode(C[alias],s['output'],bd)
 for alias,name,key,left,right in(
  ('well_paramA','actual10861ToOldWell30Support31','WellA',aft,mm),
  ('well_paramB','actual11618ToOldWell32Support33','WellB',aft,mm),
  ('well_output','oldWell34Support35ToActual12546','WellT',mm,aft)):
  assert call(alias,name,[])==I(left[key],right[key])
 for row,key in((28,'AppR'),(34,'AppT')):
  assert call('apps','outputPTGamma2AppOldToActual',[N(row)])==I(mm[key],aft[key])
  assert call('apps','outputPTGamma2AppActualToOld',[N(row)])==I(aft[key],mm[key])
 for row,key in((30,'EdgeA'),(32,'EdgeB')):
  assert call('edge','uOutputPtGamma9InnerEdgeRowToCanonical',[N(row)])==I(mm[key],aft[key])
  assert call('edge','uOutputPtGamma9InnerEdgeCanonicalToRow',[N(row)])==I(aft[key],mm[key])
 assert call('ops','neighborhoodProbe100To4096',[N(36),N(37)])==I(mm['Nb'],aft['Nb'])
 assert call('ops','neighborhoodProbe4096To100',[N(36),N(37)])==I(aft['Nb'],mm['Nb'])
 def check(c):
  assert c['parent_pins']=={k:v[1]for k,v in spec.items()}
  assert c['source_terms']=={'intake_common_P0':3196,'intake_old_gamma10':2399,'raw_old_gamma10':7355,'actual_P0':13158,'actual_gamma10':13128}
  assert c['paid_outer_U_sha256']=='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'and c['intake_sha256']=='0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af'
  assert c['full_x0_sha256']=='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'and c['whole_witness_sha256']=='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
  assert all(decode(c,c['definitions'][k])==v for k,v in defs.items())
  fs=[]
  for j,r in enumerate(c['proof']):
   if r['rule']=='CALL':result=call(r['parent'],r['export'],[decode(c,x)for x in r['args']])
   elif r['rule']=='MP':p,q=r['args'];assert 0<=p<j and 0<=q<j;x,y=arr(fs[p]);assert x==fs[q];result=y
   else:assert r['rule']=='GEN';x,p=r['args'];assert 0<=p<j;result=Qf(num(decode(c,x)),fs[p])
   assert result==decode(c,r['formula']);fs.append(result)
  assert c['endpoint']==len(fs)-1 and fs[-1]==decode(c,c['output'])==I(old,new)
 check(link);assert len(link['proof'])==224 and sum(r['rule']=='GEN'for r in link['proof'])==10
 neg=[]
 def reject(name,fn,c,mut):
  d=copy.deepcopy(c);mut(d)
  try:fn(d)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(name)
  else:raise AssertionError(('mutation accepted',name))
 for alias in('outer','filter'):
  for rule in('HYP','SUBST','CODE_ALIAS_R00'):reject(alias+'_'+rule,replay,C[alias],lambda c:c['templates'][-1]['proof'][0].__setitem__('rule',rule))
  for idx in(0,-1):reject(alias+'_drop_guard'+str(idx),replay,C[alias],lambda c:c['templates'][-1]['disequalities'].pop(idx))
 reject('wrong_source_clause',check,link,lambda c:c['source_terms'].__setitem__('raw_old_gamma10',7244))
 reject('wrong_ancestor',check,link,lambda c:c.__setitem__('paid_outer_U_sha256','0'*64))
 reject('link_SUBST',check,link,lambda c:c['proof'][0].__setitem__('rule','SUBST'))
 mi=next(j for j,r in enumerate(link['proof'])if r['rule']=='MP');gi=next(j for j,r in enumerate(link['proof'])if r['rule']=='GEN')
 reject('self_MP',check,link,lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
 reject('future_GEN',check,link,lambda c:c['proof'][gi]['args'].__setitem__(1,len(c['proof'])))
 reject('wrong_final',check,link,lambda c:c.__setitem__('output',c['definitions']['ActualGamma10']))
 for alias,forbidden in(('apps',(5,38)),('edge',(5,39))):
  for n in forbidden:
   for name in C[alias]['roots']:
    try:call(alias,name,[N(n)])
    except AssertionError:neg.append(alias+'_'+name+'_forbidden'+str(n))
    else:raise AssertionError('forbidden row accepted')
 ei=next(j for j,r in enumerate(link['proof'])if r.get('parent')=='edge');ai=next(j for j,r in enumerate(link['proof'])if r.get('parent')=='apps')
 def wrongedge(c):c['proof'][ei]['parent']='apps';c['proof'][ei]['export']='outputPTGamma2AppOldToActual'
 reject('ordinary_used_as_edge',check,link,wrongedge)
 reject('edge_wrong_row',check,link,lambda c:c['proof'][ei]['args'].__setitem__(0,c['proof'][ai]['args'][0]))
 elapsed=time.monotonic()-START;assert elapsed<25 and len(T)<50000
 report={'status':'INDEPENDENT_PT_GAMMA10_PASS_SHARED_EDGE_SOURCE_REVIEW_PENDING','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_P0_Gamma10':[7385,7355,13158,13128],'whole_substitution':[17,28],'whole_capture_events':whole_events,'local_capture_events':local_events,'free_labels':[1,28],'parents':stats,'link_rows':224,'link_GEN':10,'negative_controls':neg,'seconds':elapsed,'endpoint_dag_terms':len(T),'pins':pins,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'helpers':{Path(mod.__file__).name:hashlib.sha256(Path(mod.__file__).read_bytes()).hexdigest()for mod in(a,b)},'scope':'New outer/filter source and complete finite nine-parent link pass. Shared edge a235949d native replay and exact row30/32 consumption pass here; independent supplier source review belongs to PRA. No whole PT/U or kernel claim.'}
 p=Path(__file__).with_name('forward-pt-gamma10-independent-check.json');p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps({'status':report['status'],'seconds':elapsed,'negatives':len(neg),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
if __name__=='__main__':main()
