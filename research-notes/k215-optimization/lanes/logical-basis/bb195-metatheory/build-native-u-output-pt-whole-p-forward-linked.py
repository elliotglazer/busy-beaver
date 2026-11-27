"""Exact old paid-U output PT -> canonical PT, consuming independently reviewed P0."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';QDIR=W/'lanes/q-machine/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
REVIEWPIN='032a51101582bcd7b5373006d77b5cd699dc72ed6a6b12d7383b5bd39909960f'
REVIEWNOTE='8c4dca455f817f507f6030e5dee5181eac976a63ba73c1ba2598ce967869da6e'
assert hashlib.sha256((K/'forward-output-pt-p0-assembly-independent-review.txt').read_bytes()).hexdigest()==REVIEWNOTE
p=K/'review_forward_output_pt_p0_assembly.py';assert hashlib.sha256(p.read_bytes()).hexdigest()==REVIEWPIN
e={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig').split('\nnegative=[]')[0],str(p),'exec'),e)
# The read-only prefix actually replays all 28 finite libraries, every child,
# and the entire P0 assembly. No receipt is accepted as a logical premise.
ct=e['ct'];I=e['I'];Q=e['Q'];Num=e['Num'];mk=e['mk'];im=e['im'];fv=e['fv'];safe=e['safe'];load=e['load'];loc=e['local'];ci=e['import_'];call_native=e['call'];native=e['native'];common=e['common'];np0=e['np0'];actual=e['actualPT'];OP=e['OP'];XP=e['XP'];P0PIN=e['CPIN'];ops=e['ops']
GPIN='72a0ad10d9fc071108a945d18a0e263f789617e6b1d53d1a391e9c40a1b4ae4a'
UPIN='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'
G=load(H/'native-u-output-pt-alpha-guard-packet.json',GPIN)
U=load(QDIR/'native-old-u-four-outer-linked-certificate.json',UPIN)
spec={
 'outer':(H/'native-u-output-pt-outer-supplier-certificate.json','0da303a9933526844833394b19cc7d927b6d8f488cfb1b7cb0272a143c6c3437'),
 'subset':(H/'native-u-output-pt-subset-supplier-certificate.json','44f760859f0c894c5ea0b0e68a16a883b2e9953bfe2eba894d75b6b892cdba30'),
 'well':(H/'native-u-output-pt-well-supplier-certificate.json','f37aa694ff784cbae4f4fc118449f7c4b98da8e9f2d873d5e7dc82d9d9399b61'),
 'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json',ops)}
for key,(path,pin)in spec.items():native(pin,str(path.relative_to(W)))
gm=loc(G);old=gm[G['definitions']['ExactUAlignedOldPT1214']];middle=gm[G['definitions']['MatrixAlignedOldPT28_29']]
rawold=ci(e['O'],7457)
assert actual==gm[G['definitions']['ActualPT13164']] and old==ci(U,U['definitions']['AlignedOldPT'])==ci(U,1214)
assert old==safe(rawold,42,26) and old!=rawold and fv(old)==fv(middle)==fv(actual)=={1,26}
def fields(j):
 ans=[]
 for z in(28,29):
  assert ct[j][:2]==('Q',Num(z));a,j=im(ct[j][2]);ans.append(a)
 a,j=im(j);ans.append(a);a,j=im(j);return ans+[a,j]
oldfields=fields(middle);newfields=fields(actual)
assert oldfields[-1]==common and newfields[-1]==np0
assert [gm[x]for x in G['definitions']['old_guard_fields']]==oldfields and [gm[x]for x in G['definitions']['actual_guard_fields']]==newfields
assert G['parent_pins']=={k:pin for k,(path,pin)in spec.items()if k!='ops'}
assert G['exports']=={'paid_outer_forward':0,'domain28_reverse':1,'domain29_reverse':2,'well_reverse':3,'subset_reverse':4}
leafresults=[]
for r in G['proof']:
 assert r['rule']=='CALL' and r['args']==[]
 f=call_native(spec[r['parent']][1],r['export'],());assert f==gm[r['formula']];leafresults.append(f)
assert leafresults==[I(old,middle)]+[I(a,b)for a,b in zip(newfields[:4],oldfields[:4])]
assert G['pending_P0_interface']=={'actual_source_term':13158,'old_common_formula':G['definitions']['old_guard_fields'][-1],'direction':'old_to_actual','proof_export':None}
assert e['assembly'](e['C'])==I(common,np0)
T=[];index={}
@lru_cache(None)
def put(j):
 t=ct[j];u=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
 if u not in index:assert len(T)<50000;index[u]=len(T);T.append(list(u))
 return index[u]
rows=[];forms=[]
def emit(rule,f,**kw):
 assert len(rows)<50000 and time.monotonic()-START<25
 rows.append({'rule':rule,**kw,'formula':put(f)});forms.append(f);return len(rows)-1
def call(alias,name,args=()):
 f=call_native(spec[alias][1],name,tuple(args));return emit('CALL',f,parent=alias,export=name,args=[put(x)for x in args])
def mp(a,b):
 p,f=im(forms[a]);assert p==forms[b];return emit('MP',f,args=[a,b])
def gen(z,p):return emit('GEN',Q(z,forms[p]),args=[put(Num(z)),p])
def imap(a,ap,b,bp,p,q):return mp(mp(call('ops','gamma0ImplicationCongruence',(a,ap,b,bp)),p),q)
root=emit('IMPORT_CHECKED_PT_P0',I(common,np0));A=common;B=np0
for k,alias,name in[(3,'subset','actualOutputPTSubset12423ToOldAligned'),(2,'well','actualWell10037ToOldWell28Support29'),(1,'domains','domain29_toFixed')]:
 gp=call(alias,name);assert forms[gp]==I(newfields[k],oldfields[k]);root=imap(oldfields[k],newfields[k],A,B,gp,root);A=I(oldfields[k],A);B=I(newfields[k],B)
g=gen(29,root);root=mp(call('ops','distribution',(A,B,Num(29))),g);A=Q(29,A);B=Q(29,B)
gp=call('domains','domain28_toFixed');root=imap(oldfields[0],newfields[0],A,B,gp,root);A=I(oldfields[0],A);B=I(newfields[0],B)
g=gen(28,root);root=mp(call('ops','distribution',(A,B,Num(28))),g);A=Q(28,A);B=Q(28,B)
assert A==middle and B==actual and forms[root]==I(middle,actual)
a=call('outer','oldOutputPT17_20ToAligned28_29');last=mp(mp(call('ops','composition',(old,middle,actual)),a),root)
assert forms[last]==I(old,actual) and len(rows)==27
pins={k:pin for k,(path,pin)in spec.items()};pins['p0']=P0PIN
D={'ActualPT13164':put(actual),'MatrixAlignedOldPT28_29':put(middle),'ExactUAlignedOldPT1214':put(old),'RawOldPT7457At42':put(rawold),'ActualP0_13158':put(np0),'OldWholeCaptureSafeP0':put(common),'old_guard_fields':[put(x)for x in oldfields],'actual_guard_fields':[put(x)for x in newfields]}
packet={'format':'forward-output-pt-whole-p-linked-v1','parent_pins':pins,'terms':T,'proof':rows,'endpoint':last,'output':put(I(old,actual)),'definitions':D,'source_pins':{'whole_witness':OP,'full_x0':XP,'paid_outer_U':UPIN,'alpha_guard_packet':GPIN},'source_terms':{'actual_PT':13164,'actual_P0':13158,'paid_U_old_PT':1214,'raw_old_PT':7457,'old_P0':7385},'P0_checker_sha256':REVIEWPIN,'P0_independent_review_sha256':REVIEWNOTE,'meaning':'Exact paid-U old output PT1214 implies canonical output PT13164, both at free relation26. Consumes actual full forward P0, four contravariant guards, closed GEN28/29, and paid forward principal alpha. No whole U, C2, internal compiler or kernel claim.'}
expectedD={'ActualPT13164':actual,'MatrixAlignedOldPT28_29':middle,'ExactUAlignedOldPT1214':old,'RawOldPT7457At42':rawold,'ActualP0_13158':np0,'OldWholeCaptureSafeP0':common}
def check(c):
 assert c['format']==packet['format'] and c['parent_pins']==pins and c['source_pins']==packet['source_pins'] and c['source_terms']==packet['source_terms'] and c['P0_checker_sha256']==REVIEWPIN and c['P0_independent_review_sha256']==REVIEWNOTE
 cm=loc(c);d=c['definitions'];assert set(d)==set(D)
 assert {k:cm[d[k]]for k in expectedD}==expectedD
 assert [cm[x]for x in d['old_guard_fields']]==oldfields and [cm[x]for x in d['actual_guard_fields']]==newfields
 out=[];imports=0;gens=[];calls=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_PT_P0':assert set(r)=={'rule','formula'};f=I(common,np0);imports+=1
  elif r['rule']=='CALL':assert r['parent']in spec;f=call_native(spec[r['parent']][1],r['export'],tuple(cm[v]for v in r['args']));calls.append((r['parent'],r['export']))
  elif r['rule']=='MP':p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;a,f=im(out[p]);assert a==out[q]
  else:assert r['rule']=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j and ct[cm[v]][0]=='NUM';f=mk('Q',cm[v],out[p]);gens.append(ct[cm[v]][1])
  assert f==cm[r['formula']];out.append(f)
 assert imports==1 and gens==[29,28] and c['endpoint']==len(out)-1 and out[-1]==cm[c['output']]==I(old,actual)
 for pair in [('outer','oldOutputPT17_20ToAligned28_29'),('domains','domain28_toFixed'),('domains','domain29_toFixed'),('well','actualWell10037ToOldWell28Support29'),('subset','actualOutputPTSubset12423ToOldAligned')]:assert calls.count(pair)==1
 return out[-1]
check(packet);negative=[]
def bad(name,mut):
 c=copy.deepcopy(packet);mut(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
def insert(c,j):
 ts=c['terms'];ix={tuple(t):k for k,t in enumerate(ts)}
 @lru_cache(None)
 def go(v):
  t=ct[v];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 return go(j)
def wrong(c,f):c['output']=insert(c,f);c['proof'][-1]['formula']=c['output']
bad('unpaid_P0',lambda c:c['proof'][0].__setitem__('rule','HYP'))
bad('cyclic_P0_import',lambda c:c['proof'][0].__setitem__('args',[last]))
bad('forged_P0_pin',lambda c:c['parent_pins'].__setitem__('p0','0'*64))
bad('raw42_input',lambda c:wrong(c,I(rawold,actual)))
bad('unpaid_outer_alpha',lambda c:next(r for r in c['proof']if r.get('parent')=='outer').__setitem__('rule','HYP'))
bad('wrong_Well_direction',lambda c:next(r for r in c['proof']if r.get('parent')=='well').__setitem__('export','oldWell28Support29ToActual10037'))
bad('wrong_domain_variance',lambda c:next(r for r in c['proof']if r.get('export')=='domain29_toFixed').__setitem__('export','domain29_toActual'))
bad('reversed_P0',lambda c:c['proof'][0].__setitem__('formula',insert(c,I(np0,common))))
bad('input_PS_P0',lambda c:c['definitions'].__setitem__('ActualP0_13158',insert(c,ci(e['X'],12230))))
bad('shallow_P0',lambda c:c['definitions'].__setitem__('ActualP0_13158',insert(c,ci(e['X'],11484))))
bad('PS_output',lambda c:wrong(c,I(old,e['actualPS'])))
bad('reversed_result',lambda c:wrong(c,I(actual,old)))
bad('missing_input',lambda c:wrong(c,actual))
bad('whole_U_overclaim',lambda c:wrong(c,I(e['oldU'],e['actualU'])))
mi=next(j for j,r in enumerate(rows)if r['rule']=='MP');bad('self_MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
for j,r in enumerate(rows):
 if r['rule']=='GEN':bad('wrong_GEN_'+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,insert(c,Num(26))))
assert time.monotonic()-START<25 and len(T)<50000 and len(rows)<50000
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode();assert len(raw)<=3*1048576
p=H/'native-u-output-pt-whole-p-forward-linked-certificate.json'
with p.open('xb')as f:f.write(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'WHOLE_FORWARD_OUTPUT_PT_FINITE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'terms':len(T),'rows':len(rows),'parent_pins':pins,'actual_native_parent_count':len(e['parentstats']),'native_parent_records':e['parentstats'],'matrix_child_link_rows':sum(x.get('link_rows',0)for x in e['childstats']),'matrix_assembly_rows':102,'free_labels':sorted(fv(I(old,actual))),'source_fields':packet['source_terms'],'GEN_rows':[[j,T[r['args'][0]][1]]for j,r in enumerate(rows)if r['rule']=='GEN'],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':packet['meaning']}
r=(json.dumps(report,indent=2)+'\n').encode();assert len(r)<=3*1048576
with(H/'native-u-output-pt-whole-p-forward-linked-generation.json').open('xb')as f:f.write(r)
print(json.dumps({k:v for k,v in report.items()if k!='native_parent_records'},indent=2))

