"""Independent native audit of the exact C2 support-field conversion."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
CP='f33735e890391d347f4ab9faae0543f6b4ec95c1016e3a70e210a0e64a530c2d';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='32968b6cfcc4972141ecd02636ae3c2d004b4a02dab300dca65abe5e38be700a'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1024*1024 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(K/'native-actual-c2-witness-support-certificate.json',CP);S=load(K/'x0-full-definition-block-v1.json',SP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);O=load(W/'review/q218-u-integration/native-empty-source-typed-u-constant-map-certificate.json',OP)
assert C['templates'][:97]==P['templates'] and C['terms'][:len(P['terms'])]==P['terms'] and C['source_pin']==P['source_pin'] and C['parent_certificate_sha256']==PP
ct=[];pool={};bt=[];bp={}
# Reuse only the independent reviewer's structural utilities, never producer code.
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)))
cm=canon(C['terms']);sm=canon(S['terms']);om=canon(O['terms'])
# Locate the original D/Well fields inside the actual accepted existential root.
oldout=om[O['templates'][-1]['output']];oldprem,oldex=imp(oldout);oldrow=exists(oldex,3)
assert oldrow==om[O['definitions']['Constant_row_body']]
od3,inner=conj(oldrow);sup=exists(inner,14);oldbody,oldextra=conj(sup)
assert oldbody==om[O['definitions']['PUEmptyClass_support_body']]
od14,rest=conj(oldbody);owell,rest=conj(rest)
assert [od3,od14,owell]==[om[j] for j in (6544,6548,6563)]
@lru_cache(None)
def substitute_free(j,old,new):
 t=ct[j]
 if t[0]=='NUM':return j
 if t[0]=='I':return i(substitute_free(t[1],old,new),substitute_free(t[2],old,new))
 if t[0]=='Q':
  x=ct[t[1]][1]
  if x==old:return j
  assert x!=new or old not in fv(t[2]),'capture'
  return q(x,substitute_free(t[2],old,new))
 assert t[0]=='R';return mk('R',*[num(new) if ct[k]==('NUM',old) else k for k in t[1:]])
oldfields=[substitute_free(substitute_free(j,3,22),14,23) for j in (od3,od14,owell)]
assert all(not ({22,23}&bound(j)) for j in (od3,od14,owell))
# Extract target fields from the same literal C2 output existential, at depth5.
j=sm[S['roots']['X0Constant_X17']]
for z in (19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
nd22,j=conj(exists(j,22));nd23,j=conj(exists(j,23));nwell,j=conj(j)
newfields=[nd22,nd23,nwell];assert newfields==[sm[j] for j in (24,29,9646)]
oldtype=And(oldfields[0],And(oldfields[1],oldfields[2]));newtype=And(newfields[0],And(newfields[1],newfields[2]))
expected={'OldType22_23':oldtype,'ActualC2Type22_23':newtype,**dict(zip(('OldDomain22','OldDomain23','OldWell22_23'),oldfields)),**dict(zip(('ActualC2Domain22','ActualC2Domain23','ActualC2Well22_23'),newfields))}
assert {k:cm[v] for k,v in C['definitions'].items()}==expected
s=C['templates'][-1];NAME='fixedC2WitnessSupportToActualSupport'
assert len(C['templates'])==98 and s['name']==NAME and C['roots']==[NAME] and cm[s['output']]==i(oldtype,newtype) and not s['parameters'] and not s['guards']
assert all(db(a)==db(b) for a,b in zip(oldfields,newfields)) and db(oldtype)==db(newtype)
assert [fv(j) for j in oldfields]==[frozenset((1,22)),frozenset((1,23)),frozenset((1,22,23))]
assert [fv(j) for j in oldfields]==[fv(j) for j in newfields]
assert ct[nd22][0]=='Q' and ct[ct[nd22][1]]==('NUM',23) and 23 not in fv(nd22)
assert ct[nd23][0]=='Q' and ct[ct[nd23][1]]==('NUM',24) and 23 in fv(nd23) and 23 in fv(nwell)
assert len(s['disequalities'])==113
for a,b in s['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
assert all(r['rule'] in ('CALL','MP','GEN','SYM') for r in s['proof'])
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for n in ast.parse(rp.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay']
done,sizes,depths,counts=replay(C);assert len(done)==98
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for k in (0,1,9,18,27,36,45,54,63,72,81,90,99,108,112):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][k];reject(b,'missing_guard_'+str(k))
for mode in ('drop_source_type','wrong_domain22','wrong_domain23','wrong_Well','swapped_output_coordinates','GEN23_to22','reversed_probe_CALL','bad_alpha_actual','open_HYP','self_MP','self_CALL'):
 b=copy.deepcopy(C);r=b['templates'][-1];ts=b['terms'];ix={tuple(t):j for j,t in enumerate(ts)};d=b['definitions'];f=ix['NUM',1]
 def term(*a):
  if a not in ix:ix[a]=len(ts);ts.append(list(a))
  return ix[a]
 def ii(a,b):return term('I',a,b)
 def both(a,b):return ii(ii(a,ii(b,f)),f)
 if mode=='drop_source_type':r['output']=d['ActualC2Type22_23']
 elif mode in ('wrong_domain22','wrong_domain23','wrong_Well','swapped_output_coordinates'):
  a,z,w=d['ActualC2Domain22'],d['ActualC2Domain23'],d['ActualC2Well22_23']
  if mode=='wrong_domain22':a=z
  elif mode=='wrong_domain23':z=a
  elif mode=='wrong_Well':w=d['OldWell22_23']
  else:a,z=z,a
  r['output']=ii(d['OldType22_23'],both(a,both(z,w)));r['proof'][r['endpoint']]['formula']=r['output']
 elif mode=='GEN23_to22':next(z for z in r['proof'] if z['rule']=='GEN' and ts[z['args'][0]]==['NUM',23])['args'][0]=ix['NUM',22]
 elif mode=='reversed_probe_CALL':
  z=next(z for z in r['proof'] if z['rule']=='CALL' and z['args'][0]=='neighborhoodProbe100To4096');z['args'][0]='neighborhoodProbe4096To100'
 elif mode=='bad_alpha_actual':next(z for z in r['proof'] if z['rule']=='CALL' and z['args'][0]=='nativeAlphaLiftQuantifiedInputs')['args'][1][0]=ix['NUM',1]
 elif mode=='open_HYP':r['proof'][0]['rule']='HYP'
 elif mode=='self_CALL':next(z for z in r['proof'] if z['rule']=='CALL')['args'][0]=NAME
 else:
  n,z=next((n,z) for n,z in enumerate(r['proof']) if z['rule']=='MP');z['args'][0]=n
 reject(b,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_ACTUAL_C2_SUPPORT_PASS','certificate_sha256':CP,'source_sha256':SP,'old_actual_witness_sha256':OP,'parent_sha256':PP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'templates':len(done),'literal_parent_templates':97,'old_source_fields':[6544,6548,6563],'actual_target_fields':[24,29,9646],'same_old_existential_body_checked':True,'fieldwise_debruijn_identity':True,'free_label_sets':[[1,22],[1,23],[1,22,23]],'rows':len(s['proof']),'guards':len(s['disequalities']),'rules':dict(Counter(z['rule'] for z in s['proof'])),'tree_nodes':sizes[NAME],'tree_depth':depths[NAME],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact projected support fields after free-coordinate specialization only. No proof of that outer specialization, P/U conversion, whole existential mapping, Fun, C2 or X0.'}
assert report['seconds']<25
out=H/'native-actual-c2-witness-support-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
