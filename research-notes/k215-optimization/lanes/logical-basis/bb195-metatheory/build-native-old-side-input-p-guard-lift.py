"""One exact mixed-U input guard lift; actual closed fullPS replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
PS='169a294e0ec32302322f9cae1193609045ec1b5d0ae048b99243b07cf30a57ad';OP='6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a';RP='0b0c28ba06a32ef37270a54f51790dcd24881fad8c88fb88449a4ec3fe40f62e';RV='9af4497585d21bee5d05029616ea9684cce2aaa4221fb1feedbb2f9eff13f019';RC='709d6e1464c94d118ea73177d58022fe2dfdd1359c847dfd22176413174b5fac'
for fn,pin in [('old-side-full-ps-independent-review.txt',RV),('old-side-full-ps-independent-check.json',RC)]:assert hashlib.sha256((K/fn).read_bytes()).hexdigest()==pin
receipt=json.loads((K/'old-side-full-ps-independent-check.json').read_bytes());assert receipt['certificate_sha256']==PS
path=K/'review_old_side_full_ps_v2.py';raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==RP
text=raw.decode('utf-8-sig');mark='out,gens=check(C);neg=[]';assert text.count(mark)==1
e={'__file__':str(path)};exec(compile(text.split(mark)[0]+mark.split(';')[0]+'\n',str(path),'exec'),e)
assert e['CP']==PS and time.monotonic()-START<25
p=e['p'];t=e['t'];mk=e['node'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];parts=e['parts'];ad=e['ad'];fv=e['fv'];im=e['imp'];native=e['native']
ps2,ps1=e['pss'],e['pst'];pa=e['out'][-1];assert pa==I(ps2,ps1)
O1=p['wi'](18676);O27=p['si'](4047)
d40,b=ad(O1,40);d41,b=ad(b,41);well,b=parts(b);x,E1=parts(b)
d40b,b=ad(O27,40);d41b,b=ad(b,41);wellb,b=parts(b);y,E2=parts(b)
assert (d40,d41,well,x,E1)==tuple(p['wi'](j)for j in(7627,7630,7642,7436,13085))
assert (d40b,d41b,wellb,y,E2)==tuple(p['si'](j)for j in(6,10,167,1071,4041))
assert (d40,d41,well)==(d40b,d41b,wellb)and x==ps1 and y==ps2

def both(j):
 a,f=parts(j);assert f==F;a,nb=parts(a);b,f=parts(nb);assert f==F;return a,b

def ex(j,z):
 a,f=parts(j);assert f==F and t[a][:2]==('Q',N(z));b,f=parts(t[a][2]);assert f==F;return b

def fields(j):
 dr,k=both(ex(j,42));ds,b=both(ex(k,43));w,b=both(b);pt,un=both(b);return dr,ds,w,pt,un
f1,f2=fields(E1),fields(E2)
assert all(f1[i]==f2[i]for i in(0,1,2,4))and f1[3]!=f2[3]
assert f1[3]==p['wi'](7457)and f2[3]==p['si'](1111)
def wrap(ps,out):return Q(40,I(d40,Q(41,I(d41,I(well,I(ps,out))))))
MIX=wrap(ps2,E1);assert O1==wrap(ps1,E1)and O27==wrap(ps2,E2)and MIX!=O27
assert fv(O1)==fv(MIX)==fv(O27)=={1,27}and fv(E1)=={1,27,40}
DEFS={'C1OldU18676':O1,'MixedUInputPChanged':MIX,'SpecializedC2OldU4047_NotClaimed':O27,'C1FixedExistentialOutput13085':E1,'SpecializedC2ExistentialOutput4041_NotUsed':E2,'SourcePS1071':ps2,'C1PS7436':ps1,'D40':d40,'D41':d41,'Well40_41':well,'C1OutputPT7457':f1[3],'SpecializedC2OutputPT1111_NotUsed':f2[3],'D42':f1[0],'D43':f1[1],'Well42_43':f1[2],'RetainedUnion':f1[4]}
PINS={'full_PS':PS,'ops':OP};SOURCE=copy.deepcopy(e['SOURCE']);POS={'C1_U':18676,'specialized_C2_U_not_claimed':4047,'C1_PS':7436,'specialized_C2_PS':1071,'fixed_C1_output':13085,'C1_PT_retained':7457,'specialized_PT_not_used':1111};GATE={'reader':RP,'review':RV,'receipt':RC}
rows=[]
def add(rule,args,f,**kw):rows.append({'rule':rule,'args':list(args),'formula':f,**kw});return len(rows)-1
def call(name,args):return add('CALL',args,native(name,args),parent='ops',export=name)
def mp(a,b):x,y=parts(rows[a]['formula']);assert x==rows[b]['formula'];return add('MP',[a,b],y)
def under(d,r):
 x,y=parts(rows[r]['formula']);k=mp(call('k',[I(x,y),d]),r);return mp(call('nativeS',[d,x,y]),k)
def lift(z,r):
 x,y=parts(rows[r]['formula']);g=add('GEN',[N(z),r],Q(z,rows[r]['formula']));return mp(call('distribution',[x,y,N(z)]),g)
r=add('IMPORT_CHECKED_FULL_PS',[],pa);r=mp(call('composition',[ps2,ps1,E1]),r)
assert r==2 and rows[r]['formula']==I(I(ps1,E1),I(ps2,E1))
r=under(well,r);r=under(d41,r);r=lift(41,r);assert r==13
r=under(d40,r);r=lift(40,r);assert r==20 and len(rows)==21 and rows[r]['formula']==I(O1,MIX)
terms=[];pool={}
@lru_cache(None)
def put(j):
 a=t[j];v=a if a[0]=='NUM'else(a[0],put(a[1]),put(a[2]))
 if v not in pool:assert len(terms)<50000;pool[v]=len(terms);terms.append(list(v))
 return pool[v]
srows=[]
for r in rows:
 z=copy.deepcopy(r);z['formula']=put(r['formula'])
 if r['rule']=='CALL':z['args']=[put(a)for a in r['args']]
 elif r['rule']=='GEN':z['args'][0]=put(r['args'][0])
 srows.append(z)
C={'format':'exact-old-side-input-p-guard-lift-v1','parent_pins':PINS,'positive_reader':{'path':'lanes/k-schema/viable-alternative/review_old_side_full_ps_v2.py','sha256':RP},'independent_review_gate':GATE,'source_pins':SOURCE,'source_positions':POS,'terms':terms,'definitions':{k:put(v)for k,v in DEFS.items()},'proof':srows,'endpoint':20,'output':put(I(O1,MIX)),'meaning':'C1OldU18676 -> mixed U, changing only inputPS7436 to specializedPS1071. Original Ex42/43 outputE1_13085 retained. Not O27; no reversePT or fullU/X0/kernel closure.'}
READER=copy.deepcopy(C['positive_reader'])
def check(c):
 assert time.monotonic()-START<25 and len(c['terms'])<50000
 assert c['format']=='exact-old-side-input-p-guard-lift-v1'and c['parent_pins']==PINS and c['positive_reader']==READER and c['independent_review_gate']==GATE and c['source_pins']==SOURCE and c['source_positions']==POS
 for j,a in enumerate(c['terms']):
  if a[0]=='NUM':assert len(a)==2 and type(a[1])is int and a[1]>=0
  else:assert len(a)==3 and a[0]in('I','Q','R','E')and all(type(k)is int and 0<=k<j for k in a[1:])
 ci=im(c);assert{k:ci(v)for k,v in c['definitions'].items()}==DEFS
 done=[];imports=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_FULL_PS':assert r['args']==[];v=pa;imports.append(j)
  elif r['rule']=='CALL':assert r['parent']=='ops'and r['export']in{'composition','k','nativeS','distribution'};v=native(r['export'],[ci(a)for a in r['args']])
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,v=parts(done[a]);assert x==done[b]
  else:
   assert r['rule']=='GEN';z,a=r['args'];assert type(a)is int and 0<=a<j and t[ci(z)][0]=='NUM';v=mk('Q',ci(z),done[a]);gens.append((j,t[ci(z)][1],a))
  assert v==ci(r['formula']);done.append(v)
 assert len(done)==21 and c['endpoint']==20 and ci(c['output'])==done[-1]==I(O1,MIX)
 assert imports==[0]and gens==[(11,41,10),(18,40,17)]
 assert done[2]==I(I(ps1,E1),I(ps2,E1))
 assert done[6]==I(I(well,I(ps1,E1)),I(well,I(ps2,E1)))
 assert done[10]==I(I(d41,I(well,I(ps1,E1))),I(d41,I(well,I(ps2,E1))))
 return done,gens
check(C);negative=[]
def insert(c,j):
 ix={tuple(v):k for k,v in enumerate(c['terms'])}
 @lru_cache(None)
 def go(v):
  a=t[v];z=a if a[0]=='NUM'else(a[0],go(a[1]),go(a[2]))
  if z not in ix:ix[z]=len(c['terms']);c['terms'].append(list(z))
  return ix[z]
 return go(j)
def reject(label,edit):
 bad=copy.deepcopy(C);edit(bad)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('invalid packet accepted',label))
for rule in('REVIEW_PASS','HYP','SUBST'):reject('invalid rule '+rule,lambda c,rule=rule:c['proof'][0].__setitem__('rule',rule))
reject('wrong parent hash',lambda c:c['parent_pins'].__setitem__('full_PS','0'*64))
reject('wrong source occurrence',lambda c:c['source_positions'].__setitem__('C1_U',4047))
reject('reversed composition',lambda c:c['proof'][1]['args'].__setitem__(0,c['definitions']['C1PS7436']))
reject('changed entire output witness',lambda c:c['definitions'].__setitem__('C1FixedExistentialOutput13085',c['definitions']['SpecializedC2ExistentialOutput4041_NotUsed']))
reject('output PT silently converted',lambda c:c['definitions'].__setitem__('C1OutputPT7457',c['definitions']['SpecializedC2OutputPT1111_NotUsed']))
reject('input domain swapped',lambda c:c['definitions'].__setitem__('D40',c['definitions']['D41']))
reject('input Well replaced',lambda c:c['definitions'].__setitem__('Well40_41',c['definitions']['Well42_43']))
reject('self MP',lambda c:c['proof'][2]['args'].__setitem__(0,2))
reject('open GEN41',lambda c:c['proof'][11]['args'].__setitem__(1,11))
reject('wrong inner GEN',lambda c:c['proof'][11]['args'].__setitem__(0,insert(c,N(40))))
reject('wrong outer GEN',lambda c:c['proof'][18]['args'].__setitem__(0,insert(c,N(42))))
reject('unconditional mixed U',lambda c:c.__setitem__('output',c['definitions']['MixedUInputPChanged']))
reject('full old-side U overclaim',lambda c:c.__setitem__('output',insert(c,I(O1,O27))))
reject('reverse lift',lambda c:c.__setitem__('output',insert(c,I(MIX,O1))))
missingD41=Q(40,I(d40,Q(41,I(well,I(ps2,E1)))))
reject('dropped D41',lambda c:c['definitions'].__setitem__('MixedUInputPChanged',insert(c,missingD41)))
bad=copy.deepcopy(e['C']);bad['proof'][24]['args'][1]=24
try:e['check'](bad)
except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('actual fullPS open GEN')
else:raise AssertionError('corrupt dependency accepted')
natives=e['p']['native_checks']+e['a']['native'];assert len({v['sha256']for v in natives})==12
for v in natives:
 path=W/v['path'];assert path.stat().st_size<3*1048576 and len(json.loads(path.read_bytes())['terms'])<50000
assert len(t)<50000 and len(negative)==19 and time.monotonic()-START<25
raw=(json.dumps(C,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
outpath=H/'native-old-side-input-p-guard-lift-linked-certificate.json'
with outpath.open('xb')as f:f.write(raw)
saved=json.loads(outpath.read_bytes());out,gens=check(saved)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_OLD_SIDE_INPUT_P_GUARD_LIFT_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'parent_pins':PINS,'source_pins':SOURCE,'source_positions':POS,'native_unique_libraries':12,'native_parents':natives,'component_rows':[102,15,27],'new_rows':21,'closed_GENs':gens,'free_labels':[1,27],'retained_output_witnesses':[42,43],'retained_output_source_id':13085,'mixed_distinct_from_specialized_C2':MIX!=O27,'bytes':len(raw),'serialized_terms':len(terms),'working_terms':len(t),'saved_JSON_readback':True,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':C['meaning']}
with(H/'native-old-side-input-p-guard-lift-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k!='native_parents'},indent=2))
