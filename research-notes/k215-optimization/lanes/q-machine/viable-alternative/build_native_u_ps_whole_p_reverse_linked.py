"""Assemble actual input PS -> exact paid-U old PS from fully replayed P0 and guards."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import hashlib,json,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
p=H/'review_deep_reverse_ps_p0_assembly.py';REVIEWPIN='68873607bf5d4f857761e91931e7f130054d4a611fcf837970541d481e729f5d'
assert hashlib.sha256(p.read_bytes()).hexdigest()==REVIEWPIN
e={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig').split('\nnegative=[]')[0],str(p),'exec'),e)
# The prefix actually replays all finite children and full P0 assembly once/hash.
ct=e['ct'];I=e['I'];Q=e['Q'];Num=e['Num'];mk=e['mk'];im=e['im'];fv=e['fv'];safe=e['safe'];load=e['load'];loc=e['local'];ci=e['import_'];call_native=e['call'];native=e['native'];common=e['common'];np0=e['np0'];actual=e['actualPS'];rawold=e['oldPS'];OP=e['OP'];XP=e['XP'];P0PIN=e['CPIN'];ops=e['ops']
GPIN='60738a3a3e91f34fd88ff5469b4e3f8fb07b98b91508cd918a010021db857e73'
UPIN='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'
G=load(E/'native-u-ps-alpha-guard-packet.json',GPIN)
U=load(H/'native-old-u-four-outer-linked-certificate.json',UPIN)
spec={
 'outer':(E/'native-u-ps-whole-p-outer-reverse-certificate.json','ace9325f41f6e80a8a3e1d5ab390a7fd94f5c2231a6bac4d60beebae04eae6a2'),
 'subset':(E/'native-u-ps-subset-forward-certificate.json','b33cf0995286fa97dfa4d4dbea87e94be35fd0a975b92a486c8216d8da296637'),
 'well':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
 'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json',ops)}
for key,(path,pin)in spec.items():native(pin,str(path.relative_to(W)))
gm=loc(G);old=gm[G['definitions']['ExactUAlignedOldPS1163']];middle=gm[G['definitions']['MatrixAlignedOldPS26_27']]
assert actual==gm[G['definitions']['ActualPS12236']] and old==ci(U,U['definitions']['AlignedOldPS'])==ci(U,1163)
assert old==safe(rawold,40,24) and old!=rawold and fv(old)==fv(middle)==fv(actual)=={1,24}
def fields(j):
 ans=[]
 for z in(26,27):
  assert ct[j][:2]==('Q',Num(z));a,j=im(ct[j][2]);ans.append(a)
 a,j=im(j);ans.append(a);a,j=im(j);return ans+[a,j]
oldfields=fields(middle);newfields=fields(actual)
assert oldfields[-1]==common and newfields[-1]==np0
assert [gm[x]for x in G['definitions']['old_guard_fields']]==oldfields and [gm[x]for x in G['definitions']['actual_guard_fields']]==newfields
assert G['parent_pins']=={k:pin for k,(path,pin)in spec.items()if k!='ops'}
assert G['exports']=={'paid_outer_reverse':0,'domain26_forward':1,'domain27_forward':2,'well_forward':3,'subset_forward':4}
leafresults=[]
for r in G['proof']:
 assert r['rule']=='CALL' and r['args']==[]
 f=call_native(spec[r['parent']][1],r['export'],());assert f==gm[r['formula']];leafresults.append(f)
assert leafresults==[I(middle,old)]+[I(a,b)for a,b in zip(oldfields[:4],newfields[:4])]
assert G['pending_P0_interface']=={'actual_source_term':12230,'old_common_formula':G['definitions']['old_guard_fields'][-1],'direction':'actual_to_old','proof_export':None}
# Only actual finite P0 replay supplies the formerly pending interface.
assert e['assembly'](e['C'])==I(np0,common)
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
root=emit('IMPORT_CHECKED_PS_P0',I(np0,common))
A=np0;B=common
for k,alias,name in[(3,'subset','oldDeepPSSubsetToActual11495'),(2,'well','oldWell26Support27ToActual9850'),(1,'domains','domain27_toActual')]:
 gp=call(alias,name);assert forms[gp]==I(oldfields[k],newfields[k]);root=imap(newfields[k],oldfields[k],A,B,gp,root);A=I(newfields[k],A);B=I(oldfields[k],B)
g=gen(27,root);root=mp(call('ops','distribution',(A,B,Num(27))),g);A=Q(27,A);B=Q(27,B)
gp=call('domains','domain26_toActual');root=imap(newfields[0],oldfields[0],A,B,gp,root);A=I(newfields[0],A);B=I(oldfields[0],B)
g=gen(26,root);root=mp(call('ops','distribution',(A,B,Num(26))),g);A=Q(26,A);B=Q(26,B)
assert A==actual and B==middle and forms[root]==I(actual,middle)
a=call('outer','deepPSAligned26_27ToOld17_20');last=mp(mp(call('ops','composition',(actual,middle,old)),root),a)
assert forms[last]==I(actual,old)
pins={k:pin for k,(path,pin)in spec.items()};pins['p0']=P0PIN
D={'ActualPS12236':put(actual),'MatrixAlignedOldPS26_27':put(middle),'ExactUAlignedOldPS1163':put(old),'RawOldPS7436At40':put(rawold),'ActualP0_12230':put(np0),'OldWholeCaptureSafeP0':put(common),'old_guard_fields':[put(x)for x in oldfields],'actual_guard_fields':[put(x)for x in newfields]}
packet={'format':'deep-reverse-input-ps-whole-p-linked-v1','parent_pins':pins,'terms':T,'proof':rows,'endpoint':last,'output':put(I(actual,old)),'definitions':D,'source_pins':{'whole_witness':OP,'full_x0':XP,'paid_outer_U':UPIN,'alpha_guard_packet':GPIN},'source_terms':{'actual_PS':12236,'actual_P0':12230,'paid_U_old_PS':1163,'raw_old_PS':7436,'old_P0':7385},'P0_checker_sha256':REVIEWPIN,'meaning':'Exact actual input PS12236 implies the old PS1163 consumed by the paid U outer conversion, both at free relation24. Uses the complete finite deep reverse P0 proof, four contravariant guards, closed GEN26/27, and paid reverse Alpha. No whole U, output PT or kernel claim.'}
def check(c):
 assert c['format']==packet['format'] and c['parent_pins']==pins and c['source_pins']==packet['source_pins'] and c['source_terms']==packet['source_terms'] and c['P0_checker_sha256']==REVIEWPIN
 cm=loc(c);d=c['definitions']
 assert {k:cm[d[k]]for k in D if not k.endswith('_fields')}=={k:ctvalue for k,ctvalue in [('ActualPS12236',actual),('MatrixAlignedOldPS26_27',middle),('ExactUAlignedOldPS1163',old),('RawOldPS7436At40',rawold),('ActualP0_12230',np0),('OldWholeCaptureSafeP0',common)]}
 assert [cm[x]for x in d['old_guard_fields']]==oldfields and [cm[x]for x in d['actual_guard_fields']]==newfields
 out=[];imports=0;gens=[];calls=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_PS_P0':assert set(r)=={'rule','formula'};f=I(np0,common);imports+=1
  elif r['rule']=='CALL':assert r['parent']in spec;f=call_native(spec[r['parent']][1],r['export'],tuple(cm[v]for v in r['args']));calls.append((r['parent'],r['export']))
  elif r['rule']=='MP':p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;a,f=im(out[p]);assert a==out[q]
  else:assert r['rule']=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j and ct[cm[v]][0]=='NUM';f=mk('Q',cm[v],out[p]);gens.append(ct[cm[v]][1])
  assert f==cm[r['formula']];out.append(f)
 assert imports==1 and gens==[27,26] and c['endpoint']==len(out)-1 and out[-1]==cm[c['output']]==I(actual,old)
 for pair in [('outer','deepPSAligned26_27ToOld17_20'),('domains','domain26_toActual'),('domains','domain27_toActual'),('well','oldWell26Support27ToActual9850'),('subset','oldDeepPSSubsetToActual11495')]:assert calls.count(pair)==1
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
bad('raw40_output',lambda c:wrong(c,I(actual,rawold)))
bad('unpaid_outer_alpha',lambda c:next(r for r in c['proof']if r.get('parent')=='outer').__setitem__('rule','HYP'))
bad('wrong_Well_variance',lambda c:next(r for r in c['proof']if r.get('parent')=='well').__setitem__('export','actual9850ToOldWell26Support27'))
bad('wrong_domain',lambda c:next(r for r in c['proof']if r.get('export')=='domain27_toActual').__setitem__('export','domain26_toActual'))
bad('reversed_P0',lambda c:c['proof'][0].__setitem__('formula',insert(c,I(common,np0))))
bad('shallow_P0',lambda c:c['definitions'].__setitem__('ActualP0_12230',insert(c,ci(e['X'],11484))))
bad('PT_input',lambda c:wrong(c,I(e['actualPT'],old)))
bad('reversed_result',lambda c:wrong(c,I(old,actual)))
bad('missing_input',lambda c:wrong(c,old))
bad('whole_U_overclaim',lambda c:wrong(c,I(e['actualU'],e['oldU'])))
mi=next(j for j,r in enumerate(rows)if r['rule']=='MP');bad('self_MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
for j,r in enumerate(rows):
 if r['rule']=='GEN':bad('wrong_GEN_'+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,insert(c,Num(24))))
assert time.monotonic()-START<25 and len(T)<50000 and len(rows)<50000
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode();assert len(raw)<=3*1048576
p=H/'native-u-ps-whole-p-reverse-linked-certificate.json'
with p.open('xb')as f:f.write(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'WHOLE_REVERSE_INPUT_PS_FINITE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'terms':len(T),'rows':len(rows),'parent_pins':pins,'actual_native_parent_count':len(e['parentstats']),'native_parent_records':e['parentstats'],'matrix_child_link_rows':sum(x.get('link_rows',0)for x in e['childstats']),'matrix_assembly_rows':102,'free_labels':sorted(fv(I(actual,old))),'source_fields':packet['source_terms'],'GEN_rows':[[j,T[r['args'][0]][1]]for j,r in enumerate(rows)if r['rule']=='GEN'],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':packet['meaning']}
r=(json.dumps(report,indent=2)+'\n').encode();assert len(r)<=3*1048576
with(H/'native-u-ps-whole-p-reverse-linked-generation.json').open('xb')as f:f.write(r)
print(json.dumps({k:v for k,v in report.items()if k!='native_parent_records'},indent=2))
