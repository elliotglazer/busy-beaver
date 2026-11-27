"""Independent whole old-side PS source and recursive finite-native consumption audit."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
SELF=Path(__file__).resolve();H=SELF.parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory'
START=time.monotonic();LIMIT=25
CP='169a294e0ec32302322f9cae1193609045ec1b5d0ae048b99243b07cf30a57ad'
P0='869a75a3c4820ca04196b380feb810a6deb37e98f4a99a01f441ba10d6c4f12e';ALPHA='046c784f64ea1e0c362c7caf1ff6dc7a427afb11ce5411a19cbbb9a8edc06f3b';OPS='6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'
SPECS={'p0':['review_old_side_ps_p0_assembly.py','90baf19429172716b8f1b9ed1bbdac2fb74341107b6494c62819b704df9e5ec9','out=check(C);negative=[]'],'support_alpha':['review_old_side_ps_support_alpha.py','d74ee6b97d35e33741b0bc3591defe1c8d422aeebcc323251262fbcedead0572','calls=check(C,True);neg=[]']}
GATES={'p0':['old-side-ps-p0-assembly-independent-review.txt','62d66514ed4192c9b2b965128fb7055415356da0d891b6588dbd3a300dd7057d','old-side-ps-p0-assembly-independent-check.json','6b4383b297442e2e5c72a176b8c5fb03683127b148f0851ffe6738a4ba2bd3dd'],'support_alpha':['old-side-ps-support-alpha-independent-review.txt','c98d426b7d76874c24407f8144e804a684a33619af62c296768da73f84e279c4','old-side-ps-support-alpha-independent-check.json','7e1ae3bd59a7998276db4aa57646e1bd4eab06f8583064ab84d7fadd998260e7']}
inputs={}
def read(path,pin):
 b=path.read_bytes();assert len(b)<=3*2**20 and hashlib.sha256(b).hexdigest()==pin
 inputs[str(path.relative_to(W)).replace('\\','/')]={'sha256':pin,'bytes':len(b)};return b
C=json.loads(read(M/'native-old-side-full-ps-forward-linked-certificate.json',CP))
for vs in GATES.values():
 for i in(0,2):read(E/vs[i],vs[i+1])
# These two independent readers replay actual finite native parents. No producer code,
# negative-control sections or writes are executed. A receipt supplies no formula.
envs={};phases=[]
for key,(fn,pin,mark)in SPECS.items():
 before=time.monotonic();path=E/fn;s=read(path,pin).decode('utf-8-sig');assert s.count(mark)==1
 e={'__file__':str(path)};exec(compile(s.split(mark)[0]+mark.split(';')[0]+'\n',str(path),'exec'),e);envs[key]=e
 phases.append([key,time.monotonic()-before]);assert time.monotonic()-START<LIMIT
p=envs['p0'];a=envs['support_alpha'];assert p['CP']==P0 and a['CP']==ALPHA
# One shared, exact structural carrier. Importing syntax does not import proof validity.
t=p['t'];node=p['node'];I=p['I'];Q=p['Q'];R=p['R'];N=p['num'];parts=p['parts'];ad=p['allD'];sub=p['sub'];fv=p['fv'];labs=p['labs'];F=p['F'];imp=p['import_terms']
pss=p['ps2'];pst=p['ps1'];p0s=p['p02'];p0t=p['p01'];assert fv(pss)==fv(pst)=={1,40}
assert p['si'](1071)==pss and p['wi'](7436)==pst and p['si'](1065)==p0s and p['wi'](7385)==p0t
p0arrow=p['out'][-1];assert p0arrow==I(p0s,p0t)
# Alpha's check() was actually called; its output is a closed consumed conclusion.
alpha=imp(a['C'])(a['C']['output']);assert alpha==imp(a['C'])(a['C']['proof'][14]['formula'])
d17,sq=ad(pss,17);d17b,tq=ad(pst,17);assert d17==d17b
assert t[sq][0]=='Q'and t[t[sq][1]]==('NUM',20);body=t[sq][2];assert body==p['si'](1068)
aligned_body=sub(body,20,21);aq=Q(21,aligned_body);assert alpha==I(sq,aq)
d21,b=parts(aligned_body);well,b=parts(b);subset,tail=parts(b)
td21,b=ad(tq,21);tw,b=parts(b);tsub,ttail=parts(b)
assert (d21,well,subset,tail)==(td21,tw,tsub,p0s)and ttail==p0t
assert sub(p0s,20,21)==p0s and 20 not in labs(p0s)and 21 in labs(p0s)
assert fv(p0s)==fv(p0t)=={1,17}
# Direct expansion audit of D, Well, ordered Pair/App, and binary Subset.
opfile=H/'review_c3_cycle_p0_gamma4.py';opraw=read(opfile,'1348ea3f67bc9d010f64f50f75555a95aeb19575f798ed0f39dec4eec697b965')
cls=next(st for st in ast.parse(opraw.decode('utf-8-sig')).body if isinstance(st,ast.ClassDef)and st.name=='Ops');on={};exec(compile(ast.Module(body=[cls],type_ignores=[]),str(opfile),'exec'),on)
ops=on['Ops']({'terms':[list(z)for z in t]})
for label,d in [(17,d17),(21,d21)]:ops.dom(d,label);assert ops.q(d)[0]==2
ops.well(well,17,21,100);ops.subset(subset,17,40,(6,7),100)
sd20,b=ad(sq,20);sw,b=parts(b);ss,sp0=parts(b)
ops.dom(sd20,20);ops.well(sw,17,20,100);ops.subset(ss,17,40,(6,7),100)
assert sp0==p0s and ss==subset
GOAL=I(pss,pst)
DEFS={'SourcePS1071':pss,'TargetC1PS7436':pst,'SourceP0_1065':p0s,'TargetP0_7385':p0t,'SourceSupportQ20':sq,'AlignedSupportQ21':aq,'TargetSupportQ21':tq,'D17':d17,'D21':d21,'Well17_21':well,'Subset17_40':subset}
PINS={'p0':{'path':'lanes/logical-basis/bb195-metatheory/native-old-side-ps-p0-forward-linked-certificate.json','sha256':P0},'support_alpha':{'path':'lanes/logical-basis/bb195-metatheory/native-old-side-ps-support-alpha-linked-certificate.json','sha256':ALPHA},'ops':{'path':'lanes/equality-seed/full-q-n-calculus/native-gamma0-congruence-operations-certificate.json','sha256':OPS}}
SOURCE={'specialization':p['SP'],'C1_witness':p['WP']};POS={'source_PS':1071,'target_PS':7436,'source_P0':1065,'target_P0':7385,'support_body':1068}
ALLOWED={'k','nativeS','composition','distribution'}
def native(name,args):
 assert name in ALLOWED;return p['instance'](OPS,name,args)
x,y,z=[R(n,n+100)for n in(211,212,213)]
assert native('k',[x,y])==I(x,I(y,x))
assert native('nativeS',[x,y,z])==I(I(x,I(y,z)),I(I(x,y),I(x,z)))
assert native('composition',[x,y,z])==I(I(x,y),I(I(y,z),I(x,z)))
assert native('distribution',[x,y,N(47)])==I(Q(47,I(x,y)),I(Q(47,x),Q(47,y)))
def check(c):
 assert time.monotonic()-START<LIMIT and len(c['terms'])<=50000
 assert c['format']=='exact-old-side-full-ps-forward-linked-v1'and c['parent_pins']==PINS and c['positive_replay_readers']==SPECS and c['independent_review_gates']==GATES
 assert c['source_pins']==SOURCE and c['source_positions']==POS
 for j,v in enumerate(c['terms']):
  if v[0]=='NUM':assert len(v)==2 and type(v[1])is int and v[1]>=0
  else:assert len(v)==3 and v[0]in('I','Q','R','E')and all(type(k)is int and 0<=k<j for k in v[1:])
 ci=imp(c);assert {k:ci(v)for k,v in c['definitions'].items()}==DEFS
 out=[];imports=[];gens=[];calls=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_P0':assert r['args']==[];f=p0arrow;imports.append((j,'p0'))
  elif r['rule']=='IMPORT_CHECKED_SUPPORT_ALPHA':assert r['args']==[];f=alpha;imports.append((j,'alpha'))
  elif r['rule']=='CALL':assert r['parent']=='ops';f=native(r['export'],list(map(ci,r['args'])));calls.append(r['export'])
  elif r['rule']=='MP':
   major,minor=r['args'];assert type(major)is type(minor)is int and 0<=major<j and 0<=minor<j
   ant,f=parts(out[major]);assert ant==out[minor]
  else:
   assert r['rule']=='GEN';v,prem=r['args'];assert type(prem)is int and 0<=prem<j and t[ci(v)][0]=='NUM'
   f=node('Q',ci(v),out[prem]);gens.append((j,t[ci(v)][1],prem))
  assert f==ci(r['formula']);out.append(f)
 assert len(out)==27 and c['endpoint']==26 and ci(c['output'])==out[-1]==GOAL
 assert imports==[(0,'p0'),(16,'alpha')]and gens==[(13,21,12),(24,17,23)]
 # Each exact scope is independently checked, not just the final displayed formula.
 assert out[4]==I(I(subset,p0s),I(subset,p0t))
 assert out[8]==I(I(well,I(subset,p0s)),I(well,I(subset,p0t)))
 assert out[12]==I(aligned_body,t[tq][2]) and out[15]==I(aq,tq)
 assert out[19]==I(sq,tq)and out[23]==I(I(d17,sq),I(d17,tq))
 assert calls==['k','nativeS']*3+['distribution','composition','k','nativeS','distribution']
 return out,gens
out,gens=check(C);neg=[]
def put(c,j):
 ix={tuple(z):k for k,z in enumerate(c['terms'])}
 @lru_cache(None)
 def go(v):
  z=t[v];key=z if z[0]in('NUM','VAR')else(z[0],go(z[1]),go(z[2]))
  if key not in ix:ix[key]=len(c['terms']);c['terms'].append(list(key))
  return ix[key]
 return go(j)
def reject(label,edit):
 b=copy.deepcopy(C);edit(b)
 try:check(b)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):neg.append(label)
 else:raise AssertionError(('accepted corruption',label))
reject('receipt as proof',lambda c:c['proof'][0].__setitem__('rule','REVIEW_PASS'))
reject('open HYP',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('wrong imported component',lambda c:c['proof'][16].__setitem__('rule','IMPORT_CHECKED_P0'))
reject('false parent hash',lambda c:c['parent_pins']['support_alpha'].__setitem__('sha256','0'*64))
reject('wrong source specialization',lambda c:c['source_pins'].__setitem__('specialization','0'*64))
reject('incorrect PS source position',lambda c:c['source_positions'].__setitem__('source_PS',7436))
reject('wrong operations exporter',lambda c:c['proof'][1].__setitem__('export','gamma0Identity'))
reject('old ops library attribution',lambda c:c['parent_pins']['ops'].__setitem__('sha256',a['BP']))
reject('outer domain replaced',lambda c:c['definitions'].__setitem__('D17',c['definitions']['D21']))
reject('wrong Well support',lambda c:c['definitions'].__setitem__('Well17_21',put(c,sw)))
reject('P0 changed during support alpha',lambda c:c['definitions'].__setitem__('SourceP0_1065',c['definitions']['TargetP0_7385']))
reject('subset replaced by Well',lambda c:c['definitions'].__setitem__('Subset17_40',c['definitions']['Well17_21']))
reject('future MP',lambda c:c['proof'][2]['args'].__setitem__(0,2))
reject('open inner GEN',lambda c:c['proof'][13]['args'].__setitem__(1,13))
reject('wrong support GEN label',lambda c:c['proof'][13]['args'].__setitem__(0,put(c,N(20))))
reject('wrong outer GEN label',lambda c:c['proof'][24]['args'].__setitem__(0,put(c,N(21))))
reject('wrong alpha composition',lambda c:c['proof'][18]['args'].__setitem__(1,15))
reject('drop alpha consumption',lambda c:c['proof'][19]['args'].__setitem__(1,16))
missingD21=I(pss,Q(17,I(d17,Q(21,I(well,I(subset,p0t))))))
for label,f in [('unconditional PS',pst),('reverse PS',I(pst,pss)),('missing target D21',missingD21),('missing target D17',I(pss,Q(17,tq)))]:reject(label,lambda c,f=f:c.__setitem__('output',put(c,f)))
# Genuine corruptions of actual component links and native parents bypass saved success.
for label,env,edit in [('corrupt P0 component MP',p,lambda b:b['proof'][next(j for j,r in enumerate(b['proof'])if r['rule']=='MP')]['args'].__setitem__(0,100)),('corrupt alpha component GEN',a,lambda b:b['proof'][11]['args'].__setitem__(1,11))]:
 bad=copy.deepcopy(env['C']);edit(bad)
 try:env['check'](bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):neg.append(label)
 else:raise AssertionError(('component corruption accepted',label))
for label,env,d,kind in [('native source vacuity missing guard',a,a['libs']['source_vacuity'][0],'guard'),('native Gamma10 open HYP',p,p['libs'][p['PINS']['gamma10']['certificate_sha256']][0],'hyp')]:
 bad=copy.deepcopy(d);r=bad['templates'][-1]
 if kind=='guard':r['disequalities'].pop(20)
 else:r['proof'][0]['rule']='HYP'
 try:env['replay'](bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):neg.append(label)
 else:raise AssertionError(('native corruption accepted',label))
natives=p['native_checks']+a['native'];assert len({n['sha256']for n in natives})==12
for n in natives:
 path=W/n['path'];read(path,n['sha256']);assert len(json.loads(path.read_bytes())['terms'])<=50000
assert len(t)<50000 and time.monotonic()-START<LIMIT
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_WHOLE_OLD_SIDE_PS_PASS','certificate_sha256':CP,'reader_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'source_pins':SOURCE,'source_positions':POS,'free_labels':[1,40],'unchanged_fields':['D17','D21','Well17_21','Subset17_40'],'bound21_in_P0_preserved':True,'unique_native_libraries':12,'native_parents':natives,'component_rows':[102,15],'new_rows':27,'closed_GENs':gens,'negative_controls':neg,'phases_seconds':phases,'working_terms':len(t),'inputs':inputs,'seconds':time.monotonic()-START,'scope':'Exact sourcePS1071 -> C1PS7436 only. All finite logical parents replayed; no U/X0/kernel or Gamma01/23 claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();outpath=H/'old-side-full-ps-independent-check.json'
with outpath.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('native_parents','inputs')},indent=2))

