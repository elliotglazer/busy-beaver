"""Independent whole reverse input-P review, consuming separately reviewed finite P0."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];QDIR=W/'lanes/q-machine/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
P0REVIEW='68873607bf5d4f857761e91931e7f130054d4a611fcf837970541d481e729f5d'
p=QDIR/'review_deep_reverse_ps_p0_assembly.py';assert hashlib.sha256(p.read_bytes()).hexdigest()==P0REVIEW
# Independent supplier reader: executes actual source recovery, native parent
# replay, child links and full P0 assembly, stopping before negatives/writes.
e={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig').split('\nnegative=[]')[0],str(p),'exec'),e)
ct=e['ct'];mk=e['mk'];I=e['I'];Q=e['Q'];Num=e['Num'];im=e['im'];conj=e['conj'];allguard=e['allguard'];fv=e['fv'];safe=e['safe'];ci=e['import_'];loc=e['local'];load=e['load'];call=e['call'];native=e['native'];XP=e['XP'];OP=e['OP'];P0PIN=e['CPIN'];common=e['common'];np0=e['np0'];F=Num(1)
PIN='cde99be56e31b5ce7ecf56df9a6269532bf8ad43f1ae583d2aff03b1e97ac537'
C=load(QDIR/'native-u-ps-whole-p-reverse-linked-certificate.json',PIN)
UPIN='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';GPIN='60738a3a3e91f34fd88ff5469b4e3f8fb07b98b91508cd918a010021db857e73'
U=load(QDIR/'native-old-u-four-outer-linked-certificate.json',UPIN);G=load(E/'native-u-ps-alpha-guard-packet.json',GPIN)
actual=e['actualPS'];rawold=e['oldPS'];u=ci(U,U['definitions']['OuterAlignedOldU'])
_,j=allguard(u,24);_,j=allguard(j,25);_,j=im(j);old,_=im(j)
assert old==ci(U,1163)==ci(U,U['definitions']['AlignedOldPS'])==safe(rawold,40,24)and old!=rawold
assert fv(old)==fv(actual)=={1,24}and fv(rawold)=={1,40}
# Reconstruct the exact principal-alpha target ourselves, from actual paid-U
# old PS, not the guard packet's claimed aligned formula.
assert ct[old][:2]==('Q',Num(17));b=safe(ct[old][2],17,26);d,j=im(b)
assert ct[j][:2]==('Q',Num(20));middle=Q(26,I(d,Q(27,safe(ct[j][2],20,27))))
def fields(j):
 ans=[]
 for z in(26,27):a,j=allguard(j,z);ans.append(a)
 a,j=im(j);ans.append(a);a,j=im(j);return ans+[a,j]
of,nf=fields(middle),fields(actual)
assert of[-1]==common and nf[-1]==np0 and fv(middle)=={1,24}
R=e['R'];Do=lambda v:Q(2,I(R(1,2),R(v,2)));Dn=lambda v:Q(v+1,I(R(1,v+1),R(v,v+1)))
assert of[:2]==[Do(26),Do(27)]and nf[:2]==[Dn(26),Dn(27)]
assert nf[2]==ci(e['X'],9850)and nf[3]==ci(e['X'],11495)
assert fv(of[3])==fv(nf[3])=={1,24,26}
spec={
 'outer':(E/'native-u-ps-whole-p-outer-reverse-certificate.json','ace9325f41f6e80a8a3e1d5ab390a7fd94f5c2231a6bac4d60beebae04eae6a2'),
 'subset':(E/'native-u-ps-subset-forward-certificate.json','b33cf0995286fa97dfa4d4dbea87e94be35fd0a975b92a486c8216d8da296637'),
 'well':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
 'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json',e['ops'])}
for a,(p,pin)in spec.items():native(pin,str(p.relative_to(W)))
assert G['parent_pins']=={a:pin for a,(_,pin)in spec.items()if a!='ops'}
gm=loc(G);gd=G['definitions'];assert gm[gd['ActualPS12236']]==actual and gm[gd['ExactUAlignedOldPS1163']]==old and gm[gd['MatrixAlignedOldPS26_27']]==middle
assert[gm[v]for v in gd['old_guard_fields']]==of and[gm[v]for v in gd['actual_guard_fields']]==nf
assert G['exports']=={'paid_outer_reverse':0,'domain26_forward':1,'domain27_forward':2,'well_forward':3,'subset_forward':4}
leaf=[]
for r in G['proof']:
 assert r['rule']=='CALL'and r['args']==[];f=call(spec[r['parent']][1],r['export'],());assert f==gm[r['formula']];leaf.append(f)
assert leaf==[I(middle,old)]+[I(a,b)for a,b in zip(of[:4],nf[:4])]
assert e['assembly'](e['C'])==I(np0,common)
expectedpins={a:pin for a,(_,pin)in spec.items()};expectedpins['p0']=P0PIN
expecteddefs={'ActualPS12236':actual,'MatrixAlignedOldPS26_27':middle,'ExactUAlignedOldPS1163':old,'RawOldPS7436At40':rawold,'ActualP0_12230':np0,'OldWholeCaptureSafeP0':common}
required=[('subset','oldDeepPSSubsetToActual11495'),('well','oldWell26Support27ToActual9850'),('domains','domain27_toActual'),('domains','domain26_toActual'),('outer','deepPSAligned26_27ToOld17_20')]
def check(c):
 assert c['parent_pins']==expectedpins and c['source_pins']=={'whole_witness':OP,'full_x0':XP,'paid_outer_U':UPIN,'alpha_guard_packet':GPIN}
 assert c['source_terms']=={'actual_PS':12236,'actual_P0':12230,'paid_U_old_PS':1163,'raw_old_PS':7436,'old_P0':7385}and c['P0_checker_sha256']==P0REVIEW
 cm=loc(c);d=c['definitions'];assert set(d)==set(expecteddefs)|{'old_guard_fields','actual_guard_fields'}
 assert{k:cm[d[k]]for k in expecteddefs}==expecteddefs and[cm[v]for v in d['old_guard_fields']]==of and[cm[v]for v in d['actual_guard_fields']]==nf
 out=[];imports=0;gens=[];consumed=[]
 for j,r in enumerate(c['proof']):
  rule=r['rule']
  if rule=='IMPORT_CHECKED_PS_P0':assert set(r)=={'rule','formula'};f=I(np0,common);imports+=1
  elif rule=='CALL':
   assert r['parent']in spec;f=call(spec[r['parent']][1],r['export'],tuple(cm[v]for v in r['args']));consumed.append((r['parent'],r['export']))
  elif rule=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,f=im(out[a]);assert x==out[b]
  else:
   assert rule=='GEN';v,k=r['args'];assert type(k)is int and 0<=k<j and ct[cm[v]][0]=='NUM';f=mk('Q',cm[v],out[k]);gens.append((j,ct[cm[v]][1]))
  assert f==cm[r['formula']];out.append(f)
 assert len(out)==27 and imports==1 and gens==[(13,27),(20,26)]and c['endpoint']==26 and out[-1]==cm[c['output']]==I(actual,old)
 assert all(consumed.count(pair)==1 for pair in required)
 return out
rows=check(C)
# Check the precise intermediate formula at each surrounding constructor.
A,B=np0,common
for row,k in((4,3),(8,2),(12,1)):
 A,B=I(nf[k],A),I(of[k],B);assert rows[row]==I(A,B)
A,B=Q(27,A),Q(27,B);assert rows[15]==I(A,B)
A,B=I(nf[0],A),I(of[0],B);assert rows[19]==I(A,B)
A,B=Q(26,A),Q(26,B);assert A==actual and B==middle and rows[22]==I(A,B)
negative=[]
def put(c,j):
 ts=c['terms'];ix={tuple(t):k for k,t in enumerate(ts)}
 @lru_cache(None)
 def add(v):
  t=ct[v];z=t if t[0]=='NUM'else(t[0],add(t[1]),add(t[2]))
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 return add(j)
def reject(label,change):
 assert time.monotonic()-START<25
 c=copy.deepcopy(C);change(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
def wrong(c,f):c['output']=put(c,f);c['proof'][-1]['formula']=c['output']
reject('raw free40 target',lambda c:wrong(c,I(actual,rawold)))
reject('unpaid principal alpha omitted',lambda c:wrong(c,I(actual,middle)))
reject('whole U claim',lambda c:wrong(c,I(e['actualU'],e['oldU'])))
reject('PT input',lambda c:wrong(c,I(e['actualPT'],old)))
reject('opposite direction',lambda c:wrong(c,I(old,actual)))
reject('unconditional oldP',lambda c:wrong(c,old))
reject('P0 import as HYP',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('circular P0 import',lambda c:c['proof'][0].__setitem__('args',[26]))
reject('forged P0 pin',lambda c:c['parent_pins'].__setitem__('p0','0'*64))
reject('reverse P0 matrix',lambda c:c['proof'][0].__setitem__('formula',put(c,I(common,np0))))
reject('shallow P0 matrix',lambda c:c['proof'][0].__setitem__('formula',put(c,I(ci(e['X'],11484),common))))
reject('raw unsubst old P0',lambda c:c['proof'][0].__setitem__('formula',put(c,I(np0,e['op0']))))
reject('wrong guard field',lambda c:c['definitions']['old_guard_fields'].__setitem__(3,c['definitions']['actual_guard_fields'][3]))
for alias,other in(('well','actual9850ToOldWell26Support27'),('subset','actual11495ToOldDeepPSSubset'),('outer','unpaidAlpha')):
 reject(alias+' reversed or unpaid',lambda c,alias=alias,other=other:next(r for r in c['proof']if r.get('parent')==alias).__setitem__('export',other))
reject('wrong domain27',lambda c:next(r for r in c['proof']if r.get('export')=='domain27_toActual').__setitem__('export','domain26_toActual'))
for j in(13,20):reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(c,Num(24))))
reject('self MP',lambda c:c['proof'][3]['args'].__setitem__(0,3))
reject('wrong final premise',lambda c:c['proof'][-1]['args'].__setitem__(1,0))
reject('forged alpha source pin',lambda c:c['source_pins'].__setitem__('alpha_guard_packet','0'*64))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_WHOLE_REVERSE_PS_PASS','certificate_sha256':PIN,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'P0_supplier_sha256':P0PIN,'distinct_P0_reader_sha256':P0REVIEW,'distinct_P0_review_sha256':'01b6b07530d16b1a7105a60c63ee7ee04d1227f29ea7f772be6e4324288b222c','guard_packet_sha256':GPIN,'source_pins':C['source_pins'],'parent_pins':expectedpins,'source_PS_P0':[12236,12230],'old_paid_PS_id':1163,'raw_old_PS_id_not_output':7436,'free_labels':[1,24],'unique_native_libraries':len(e['parentstats']),'matrix_child_link_rows':sum(x.get('link_rows',0)for x in e['childstats']),'matrix_assembly_rows':102,'wholePS_rows':27,'GEN_rows':[[13,27],[20,26]],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Independent exact source and27-row wholePS assembly acceptance, consuming separately reviewed fullP0 and guard/alpha proofs with actual replay. It proves actualPS12236 to exact paid-U oldPS1163 only; no forwardPT/U/full interpretation/kernel claim.'}
assert report['seconds']<25
p=H/'whole-reverse-ps-independent-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
