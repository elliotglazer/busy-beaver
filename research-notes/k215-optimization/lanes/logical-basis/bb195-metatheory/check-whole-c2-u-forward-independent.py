"""Independent exact whole C2 U audit; gated by distinct whole-PT acceptance."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,hashlib,json,copy,time,sys
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';QDIR=W/'lanes/q-machine/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus'
assert len(sys.argv)==4,'Expected whole-U SHA256, distinct whole-PT review relative path, review SHA256'
PIN,PTREVIEWPATH,PTREVIEWPIN=sys.argv[1:];assert len(PIN)==len(PTREVIEWPIN)==64
assert hashlib.sha256((W/PTREVIEWPATH).read_bytes()).hexdigest()==PTREVIEWPIN
START=time.monotonic()
def prefix(path,pin,marker):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 txt=raw.decode('utf-8-sig');assert txt.count(marker)==1
 out={'__file__':str(path)};exec(compile(txt.split(marker)[0],str(path),'exec'),out);return out
PTMREADER='032a51101582bcd7b5373006d77b5cd699dc72ed6a6b12d7383b5bd39909960f'
e=prefix(K/'review_forward_output_pt_p0_assembly.py',PTMREADER,'\nnegative=[]')
ct=e['ct'];mk=e['mk'];I=e['I'];Q=e['Q'];Num=e['Num'];R=e['R'];im=e['im'];conj=e['conj'];allguard=e['allguard'];ex=e['ex'];fv=e['fv'];safe=e['safe'];ci=e['import_'];loc=e['local'];load=e['load'];native=e['native'];call=e['call'];F=Num(1)
X=e['X'];O=e['O'];XP=e['XP'];OP=e['OP'];oldU=e['oldU'];actualU=e['actualU']
OUTPIN='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'
OUT=load(QDIR/'native-old-u-four-outer-linked-certificate.json',OUTPIN)
alignedU=ci(OUT,OUT['definitions']['OuterAlignedOldU'])
assert oldU==ci(O,18676)==ci(OUT,OUT['definitions']['OldU18676']) and actualU==ci(X,13199)
assert actualU!=ci(X,9325) and fv(oldU)==fv(alignedU)==fv(actualU)=={1,22}
def fields(j,labels):
 ds,j=allguard(j,labels[0]);cs,j=allguard(j,labels[1]);ws,j=im(j);ps,j=im(j)
 dt,j=conj(ex(j,labels[2]));tc,j=conj(ex(j,labels[3]));wt,j=conj(j);pt,un=conj(j)
 return {'D_S':ds,'D_supportS':cs,'WellS':ws,'PS':ps,'D_T':dt,'D_supportT':tc,'WellT':wt,'PT':pt,'Union':un}
of=fields(alignedU,[24,25,26,27]);nf=fields(actualU,[24,25,26,27]);rf=fields(oldU,[40,41,42,43])
assert [of[k]for k in('WellS','PS','WellT','PT','Union')]==[ci(OUT,j)for j in(947,1163,970,1214,1223)]
assert [nf[k]for k in('D_S','D_supportS','WellS','PS','D_T','D_supportT','WellT','PT','Union')]==[ci(X,j)for j in(34,375,9788,12236,380,589,9850,13164,13175)]
assert of['PS']==safe(rf['PS'],40,24) and of['PT']==safe(rf['PT'],42,26)
assert rf['PS']==ci(O,7436) and rf['PT']==ci(O,7457) and of['PS']!=rf['PS'] and of['PT']!=rf['PT']
And=lambda a,b:I(I(a,I(b,F)),F)
Ex=lambda z,b:I(Q(z,I(b,F)),F)
def build(f):
 return Q(24,I(f['D_S'],Q(25,I(f['D_supportS'],I(f['WellS'],I(f['PS'],Ex(26,And(f['D_T'],Ex(27,And(f['D_supportT'],And(f['WellT'],And(f['PT'],f['Union']))))))))))))
assert build(of)==alignedU and build(nf)==actualU
Do=lambda z:Q(2,I(R(1,2),R(z,2)))
Dn=lambda z:Q(z+1,I(R(1,z+1),R(z,z+1)))
for key,z in [('D_S',24),('D_supportS',25),('D_T',26),('D_supportT',27)]:assert of[key]==Do(z) and nf[key]==Dn(z)
for fs in(of,nf):
 assert fv(fs['PS'])=={1,24} and fv(fs['PT'])=={1,26}
 assert fv(fs['WellS'])=={1,24,25} and fv(fs['WellT'])=={1,26,27} and fv(fs['Union'])=={1,22,24,26}
# Distinct reviewed wholePS and outer-U readers replay their actual dependencies.
ps=prefix(H/'check-whole-reverse-ps-independent.py','f9743775f24c22ef8c2ddc58e546496164021704655441edcbdddb8109b3c447','\nnegative=[]')
assert ps['check'](ps['C'])[-1]==ps['I'](ps['actual'],ps['old'])
psformula=ci(ps['C'],ps['C']['output']);assert psformula==I(nf['PS'],of['PS'])
outer=prefix(K/'review_old_u_four_outer.py','41e8c1ce71a6907c27d9174704198e5d2135982b8a5c5c7c098c5889ee3e4964',';neg=[]')
assert outer['check_link'](outer['L'])
outerformula=ci(outer['L'],outer['L']['output']);assert outerformula==I(oldU,alignedU)
PTPIN='9f1a275a73b141c436b0269c60418820e15c701c941097e72d4b3cbc5cf4d6ac'
PT=load(H/'native-u-output-pt-whole-p-forward-linked-certificate.json',PTPIN)
ptspec={
'outer':(H/'native-u-output-pt-outer-supplier-certificate.json','0da303a9933526844833394b19cc7d927b6d8f488cfb1b7cb0272a143c6c3437'),
'subset':(H/'native-u-output-pt-subset-supplier-certificate.json','44f760859f0c894c5ea0b0e68a16a883b2e9953bfe2eba894d75b6b892cdba30'),
'well':(H/'native-u-output-pt-well-supplier-certificate.json','f37aa694ff784cbae4f4fc118449f7c4b98da8e9f2d873d5e7dc82d9d9399b61'),
'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(E/'native-gamma0-congruence-operations-certificate.json',e['ops'])}
for alias,(path,pin)in ptspec.items():native(pin,str(path.relative_to(W)))
assert PT['parent_pins']=={**{k:p for k,(_,p)in ptspec.items()},'p0':e['CPIN']}
pm=loc(PT);d=PT['definitions'];assert pm[d['ExactUAlignedOldPT1214']]==of['PT'] and pm[d['ActualPT13164']]==nf['PT']
po=[];imports=0;pg=[]
for j,r in enumerate(PT['proof']):
 if r['rule']=='IMPORT_CHECKED_PT_P0':assert set(r)=={'rule','formula'};f=e['assembly'](e['C']);imports+=1
 elif r['rule']=='CALL':assert r['parent']in ptspec;f=call(ptspec[r['parent']][1],r['export'],tuple(pm[v]for v in r['args']))
 elif r['rule']=='MP':a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,f=im(po[a]);assert x==po[b]
 else:assert r['rule']=='GEN';v,a=r['args'];assert type(a)is int and 0<=a<j and ct[pm[v]][0]=='NUM';f=mk('Q',pm[v],po[a]);pg.append(ct[pm[v]][1])
 assert f==pm[r['formula']];po.append(f)
assert imports==1 and pg==[29,28] and len(po)==27 and PT['endpoint']==26 and po[-1]==pm[PT['output']]==I(of['PT'],nf['PT'])
# Remaining finite suppliers are rechecked in the same exact-native reader.
spec={
'domains':ptspec['domains'],
'input_well':(QDIR/'native-u-input-well24support25-certificate.json','516eda7541ff4751c5f7db988c6ca1a2f28b13edd940b861502d410e5bb2bf71'),
'output_well':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
'union':(QDIR/'native-actual-c2-u-union-certificate.json','75a117a822fecf5063d569d8852a543e7ec47168a6458a2f68cc5a814a790e5a'),
'ops':ptspec['ops']}
for key,(path,pin)in spec.items():native(pin,str(path.relative_to(W)))
expectedcalls=[
 ('domains','domainFreshToProbe2',(Num(24),Num(25)),'D_S',True),
 ('domains','domainFreshToProbe2',(Num(25),Num(26)),'D_supportS',True),
 ('input_well','actual9788ToOldWell24Support25',(),'WellS',True),
 ('domains','domainProbe2ToFresh',(Num(26),Num(27)),'D_T',False),
 ('domains','domainProbe2ToFresh',(Num(27),Num(28)),'D_supportT',False),
 ('output_well','oldWell26Support27ToActual9850',(),'WellT',False),
 ('union','fixedUnion22_24_26ToActualC2Union',(),'Union',False)]
for alias,name,args,key,reverse in expectedcalls:
 a,b=(nf[key],of[key])if reverse else(of[key],nf[key])
 assert call(spec[alias][1],name,args)==I(a,b)
C=load(K/'native-whole-c2-u-forward-linked-certificate.json',PIN)
checked={'PS':psformula,'PT':po[-1],'OUTER_U':outerformula}
pins={k:p for k,(_,p)in spec.items()};pins.update({'PS':'cde99be56e31b5ce7ecf56df9a6269532bf8ad43f1ae583d2aff03b1e97ac537','PT':PTPIN,'OUTER_U':OUTPIN})
expecteddefs={'OldU18676':oldU,'PaidOuterAlignedU1247':alignedU,'ActualU13199':actualU}
def check(c):
 assert c['format']=='exact-whole-c2-u-forward-linked-v1' and c['parent_pins']==pins
 assert c['source_intake_sha256']=='c44c68d16493bf35e9a33d8779fefa676b8a81eefaeffa1d6809f5257a7c369d' and c['PT_independent_review_sha256']==PTREVIEWPIN
 cm=loc(c);defs=c['definitions'];assert set(defs)==set(expecteddefs)|{'old_fields','actual_fields'}
 assert{k:cm[defs[k]]for k in expecteddefs}==expecteddefs
 assert{k:cm[v]for k,v in defs['old_fields'].items()}==of and{k:cm[v]for k,v in defs['actual_fields'].items()}==nf
 out=[];refs=[];gens=[];calls=[];subproofs={}
 for j,r in enumerate(c['proof']):
  if r['rule'].startswith('IMPORT_CHECKED_'):
   key=r['rule'][15:];assert key in checked and set(r)=={'rule','formula'};f=checked[key];refs.append(key)
  elif r['rule']=='CALL':
   assert r['parent']in spec;args=tuple(cm[v]for v in r['args']);f=call(spec[r['parent']][1],r['export'],args);calls.append((r['parent'],r['export'],args))
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,f=im(out[a]);assert x==out[b]
  else:
   assert r['rule']=='GEN';v,a=r['args'];assert type(a)is int and 0<=a<j and ct[cm[v]][0]=='NUM';f=mk('Q',cm[v],out[a]);gens.append(ct[cm[v]][1])
  assert f==cm[r['formula']];out.append(f);subproofs[f]=j
 assert sorted(refs)==['OUTER_U','PS','PT'] and gens==[27,26,25,24]
 assert c['endpoint']==len(out)-1 and out[-1]==cm[c['output']]==I(oldU,actualU)
 for alias,name,args,_,_ in expectedcalls:assert calls.count((alias,name,args))==1
 assert I(alignedU,actualU)in subproofs
 # Exact covariant payload and both unchanged witnesses are visible in the derivation.
 for name in('WellT','PT','Union'):assert of[name]!=nf[name]
 def payload(fs):return And(fs['WellT'],And(fs['PT'],fs['Union']))
 old27=Ex(27,And(of['D_supportT'],payload(of)));new27=Ex(27,And(nf['D_supportT'],payload(nf)))
 old26=Ex(26,And(of['D_T'],old27));new26=Ex(26,And(nf['D_T'],new27))
 for a,b in[(payload(of),payload(nf)),(old27,new27),(old26,new26)]:assert I(a,b)in subproofs
 return out,gens,refs,calls
out,gens,refs,calls=check(C)
negative=[]
def put(c,j):
 ts=c['terms'];pool={tuple(t):k for k,t in enumerate(ts)}
 @lru_cache(None)
 def add(v):
  t=ct[v];z=t if t[0]=='NUM'else(t[0],add(t[1]),add(t[2]))
  if z not in pool:pool[z]=len(ts);ts.append(list(z))
  return pool[z]
 return add(j)
def wrong(c,f):c['output']=put(c,f);c['proof'][-1]['formula']=c['output']
def reject(name,change):
 assert time.monotonic()-START<25
 c=copy.deepcopy(C);change(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
for key in('PS','PT','OUTER_U'):
 j=next(j for j,r in enumerate(C['proof'])if r['rule']=='IMPORT_CHECKED_'+key)
 reject('unproved '+key,lambda c,j=j:c['proof'][j].__setitem__('rule','HYP'))
 reject('cyclic '+key,lambda c,j=j:c['proof'][j].__setitem__('args',[c['endpoint']]))
reject('forged PT dependency',lambda c:c['parent_pins'].__setitem__('PT','0'*64))
reject('wrong distinct PT review',lambda c:c.__setitem__('PT_independent_review_sha256','0'*64))
reject('reversed U',lambda c:wrong(c,I(actualU,oldU)))
reject('lost old input',lambda c:wrong(c,actualU))
reject('unpaid outer U',lambda c:wrong(c,I(alignedU,actualU)))
reject('C1 U confusion',lambda c:wrong(c,I(oldU,ci(X,9325))))
reject('oldPT retained',lambda c:wrong(c,I(oldU,build({**nf,'PT':of['PT']}))))
reject('PS used for PT',lambda c:c['definitions']['actual_fields'].__setitem__('PT',c['definitions']['actual_fields']['PS']))
for j,r in enumerate(C['proof']):
 if r['rule']=='GEN':reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(c,Num(22))))
for alias,export in [('input_well','oldWell24Support25ToActual9788'),('output_well','actual9850ToOldWell26Support27')]:
 reject('wrong variance '+alias,lambda c,alias=alias,export=export:next(r for r in c['proof']if r.get('parent')==alias).__setitem__('export',export))
mi=next(j for j,r in enumerate(C['proof'])if r['rule']=='MP')
reject('self MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('wrong final premise',lambda c:c['proof'][-1]['args'].__setitem__(1,0))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_WHOLE_C2_U_FORWARD_PASS','certificate_sha256':PIN,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'distinct_PT_review':{'path':PTREVIEWPATH,'sha256':PTREVIEWPIN},'source_pins':{'old_witness':OP,'canonical_X0':XP,'paid_outer_U':OUTPIN},'exact_old_U':18676,'exact_canonical_U':13199,'excluded_C1_U':9325,'free_labels':[1,22],'retained_witnesses':[26,27],'linked_rows':len(C['proof']),'GEN_labels':gens,'PS_replayed_rows':len(ps['C']['proof']),'PT_replayed_rows':len(PT['proof']),'PT_P0_replayed_rows':102,'PT_child_replayed_rows':sum(z.get('link_rows',0)for z in e['childstats']),'PT_and_extra_native_libraries':len(e['parentstats']),'PS_native_libraries':len(ps['e']['parentstats']),'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Independent new whole-U source/assembly audit. Own wholePT production is consumed only with a distinct independent review and actual proof replay. Exact18676->13199, not C1U9325, wholeC2, X0, cardinalD/J or a kernel theorem.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(H/'whole-c2-u-forward-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps(report,indent=2))

