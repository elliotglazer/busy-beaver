"""Exact source-field C2 support conversion and compact negative checks."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];START=time.monotonic()
CP='f33735e890391d347f4ab9faae0543f6b4ec95c1016e3a70e210a0e64a530c2d';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='32968b6cfcc4972141ecd02636ae3c2d004b4a02dab300dca65abe5e38be700a'
def load(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(H/'native-actual-c2-witness-support-certificate.json',CP);P=load(H/'native-neighborhood-probe-change-certificate.json',PP);S=load(H/'x0-full-definition-block-v1.json',SP);O=load(W/'review/q218-u-integration/native-empty-source-typed-u-constant-map-certificate.json',OP)
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
def parser(c):
 ts=c['terms'];F=next(i for i,t in enumerate(ts) if t==['NUM',1])
 def I(j):assert ts[j][0]=='I';return ts[j][1:]
 def A(j):
  x,f=I(j);assert f==F;a,nb=I(x);b,f=I(nb);assert f==F;return a,b
 def E(j,z):
  x,f=I(j);assert f==F;t=ts[x];assert t[0]=='Q' and ts[t[1]]==['NUM',z];b,f=I(t[2]);assert f==F;return b
 def D(j,z):
  t=ts[j];assert t[0]=='Q' and ts[t[1]]==['NUM',z];return I(t[2])
 return I,A,E,D
io,ao,eo,do=parser(O);D3,e14=ao(O['definitions']['Constant_row_body']);body=eo(e14,14);support,_=ao(body);assert support==O['definitions']['PUEmptyClass_support_body'];D14,rem=ao(support);W314,rem=ao(rem);assert (D3,D14,W314)==(6544,6548,6563)
isrc,asrc,esrc,dsrc=parser(S);j=S['roots']['X0Constant_X17']
for z in (19,20,21):_,j=dsrc(j,z)
for _ in range(5):_,j=isrc(j)
D22,j=asrc(esrc(j,22));D23,j=asrc(esrc(j,23));W2223,j=asrc(j);assert W2223==9646
SOURCE_FIELDS=[D3,D14,W314];TARGET_FIELDS=[D22,D23,W2223]
def check(c):
 assert time.monotonic()-START<25
 ts=c['terms'];pool={tuple(t):i for i,t in enumerate(ts)};I=lambda a,b:pool['I',a,b];N=lambda a:I(a,pool['NUM',1]);A=lambda a,b:N(I(a,N(b)))
 assert c['parent_certificate_sha256']==PP and c['templates'][:97]==P['templates'] and ts[:len(P['terms'])]==P['terms'] and len(c['templates'])==98
 @lru_cache(None)
 def old(j,bound=frozenset()):
  t=O['terms'][j]
  if t[0]=='NUM':assert t[1]==1;return pool['NUM',1]
  if t[0]=='I':return I(old(t[1],bound),old(t[2],bound))
  if t[0]=='R':
   labels=[O['terms'][k][1] for k in t[1:]];labels=[({3:22,14:23}.get(x,x) if x not in bound else x) for x in labels]
   return pool['R',*[pool['NUM',x] for x in labels]]
  assert t[0]=='Q';z=O['terms'][t[1]][1];assert z not in (22,23)
  return pool['Q',pool['NUM',z],old(t[2],bound|{z})]
 @lru_cache(None)
 def target(j):
  t=S['terms'][j];return pool[tuple(t)] if t[0]=='NUM' else pool[t[0],target(t[1]),target(t[2])]
 of=list(map(old,SOURCE_FIELDS));nf=list(map(target,TARGET_FIELDS));left=A(of[0],A(of[1],of[2]));right=A(nf[0],A(nf[1],nf[2]))
 assert c['definitions']==dict(zip(['OldType22_23','ActualC2Type22_23','OldDomain22','OldDomain23','OldWell22_23','ActualC2Domain22','ActualC2Domain23','ActualC2Well22_23'],[left,right,*of,*nf]))
 sc=c['templates'][-1];name='fixedC2WitnessSupportToActualSupport';assert c['roots']==[name] and sc['name']==name and sc['output']==I(left,right) and not(sc['parameters'] or sc['guards'])
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='R':return frozenset(ts[k][1] for k in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 assert fv(left)==fv(right)=={1,22,23};assert fv(nf[0])=={1,22} and fv(nf[1])=={1,23}
 assert S['terms'][D22][0]=='Q' and S['terms'][S['terms'][D22][1]]==['NUM',23]
 assert S['terms'][D23][0]=='Q' and S['terms'][S['terms'][D23][1]]==['NUM',24]
 guards=[]
 for a,b in sc['disequalities']:
  assert ts[a][0]==ts[b][0]=='NUM' and type(ts[a][1])is int and type(ts[b][1])is int and ts[a][1]!=ts[b][1]
  guards.append(tuple(sorted((ts[a][1],ts[b][1]))))
 assert len(guards)==len(set(guards))==113
 assert all(row['rule'] not in ('HYP','GATE','CODE_ALIAS_R00') for row in sc['proof'])
 done,sizes,depths,counts=replay(c)
 return {'templates':len(done),'terms':len(ts),'old_source_fields':SOURCE_FIELDS,'actual_target_fields':TARGET_FIELDS,'free_labels':[1,22,23],'guards':sorted(guards),'rows':len(sc['proof']),'rules':dict(Counter(row['rule'] for row in sc['proof'])),'tree_nodes':sizes[name],'tree_depth':depths[name]}
result=check(C);negative=[]
for mode in ('drop_source_type','drop_target_row_domain','drop_target_support_domain','wrong_old_Well','wrong_actual_Well','exchange_row_support','wrong_GEN','wrong_probe_direction','open_HYP','self_MP'):
 b=copy.deepcopy(C);sc=b['templates'][-1];ts=b['terms'];pool={tuple(t):i for i,t in enumerate(ts)};d=b['definitions']
 if mode=='drop_source_type':sc['output']=d['ActualC2Type22_23']
 elif mode=='drop_target_row_domain':d['ActualC2Domain22']=d['ActualC2Domain23']
 elif mode=='drop_target_support_domain':d['ActualC2Domain23']=d['ActualC2Domain22']
 elif mode=='wrong_old_Well':d['OldWell22_23']=d['OldDomain22']
 elif mode=='wrong_actual_Well':d['ActualC2Well22_23']=d['OldWell22_23']
 elif mode=='exchange_row_support':d['OldDomain22'],d['OldDomain23']=d['OldDomain23'],d['OldDomain22']
 elif mode=='wrong_GEN':
  r=next(r for r in sc['proof'] if r['rule']=='GEN' and r['args'][0]==pool['NUM',24]);r['args'][0]=pool['NUM',23]
 elif mode=='wrong_probe_direction':next(r for r in sc['proof'] if r['rule']=='CALL' and r['args'][0]=='neighborhoodProbe100To4096')['args'][0]='neighborhoodProbe4096To100'
 elif mode=='open_HYP':sc['proof'][0]['rule']='HYP'
 else:
  j,r=next((j,r) for j,r in enumerate(sc['proof']) if r['rule']=='MP');r['args'][0]=j
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
for idx in (0,1,10,20,30,40,50,60,70,80,90,100,112):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][idx]
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('missing_guard_'+str(idx))
 else:raise AssertionError(idx)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'ACTUAL_C2_SUPPORT_LOCAL_CHECKS_PASS','certificate_sha256':CP,'old_witness_sha256':OP,'source_x0_sha256':SP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact same-coordinate support-field conversion only. Whole existential/free-role mapping and P/U conversion remain separate.'}
out=H/'native-actual-c2-witness-support-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'rows':result['rows'],'guards':len(result['guards']),'negatives':len(negative),'seconds':report['seconds'],'rules':result['rules']},indent=2))
