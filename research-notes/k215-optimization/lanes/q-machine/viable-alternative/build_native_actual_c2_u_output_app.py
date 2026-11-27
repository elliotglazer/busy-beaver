"""Bounded native conversion for the output App atom of actual C2 U."""
from pathlib import Path
from functools import lru_cache, wraps
from collections import Counter
from datetime import datetime, timezone
import ast, copy, hashlib, json, time
H=Path(__file__).resolve().parent; W=H.parents[2]
K=W/'lanes/k-schema/viable-alternative'; M=W/'lanes/logical-basis/bb195-metatheory'
INPUTS={
 'parent':(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'source':(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
 'old':(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'),
 'builder':(M/'native-atom-alpha.py','903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'),
 'driver':(K/'build_native_recursive_example.py','03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'),
 'required':(M/'build-native-empty-row-supported-well.py','560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'),
 'align':(K/'build_native_actual_c2_constant_edge.py','ad1034463d7b92b37c50ee87891ea31c155fcc04196c5c1e8ace48b57ad63495'),
 'reader':(M/'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750')}
for p,pin in INPUTS.values():
 raw=p.read_bytes(); assert len(raw)<=3*1048576; assert hashlib.sha256(raw).hexdigest()==pin,str(p)
def load(key):return json.loads(INPUTS[key][0].read_text(encoding='utf-8'))
def funcs(key,names=None):
 p=INPUTS[key][0]; body=[n for n in ast.parse(p.read_text(encoding='utf-8')).body if isinstance(n,ast.FunctionDef) and (names is None or n.name in names)]
 exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),globals())
base=load('parent'); prefix=copy.deepcopy(base); terms=base['terms']; ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']}; nodes=[]; ni={}; hypid=0
funcs('builder'); F=T('NUM',1); ZERO=T('NUM',0)
stack=[]; trace=[]; branches=Counter(); funcs('driver'); funcs('required',{'required'})
ff=('F',); funcs('align',{'parse','aa','iff','nb','parse_nb','implication_map','align'})
source=load('source'); old=load('old')
def extract_u(c,root,expected_labels):
 ts=c['terms']; false=next(i for i,t in enumerate(ts) if t==['NUM',1])
 def imp(j):t=ts[j]; assert t[0]=='I'; return t[1:]
 def both(j):p,f=imp(j); assert f==false; a,nb=imp(p); b,f=imp(nb); assert f==false; return a,b
 def allD(j):t=ts[j]; assert t[0]=='Q'; d,b=imp(t[2]); return ts[t[1]][1],d,b
 def exD(j):q,f=imp(j); assert f==false; t=ts[q]; assert t[0]=='Q'; b,f=imp(t[2]); assert f==false; d,b=both(b); return ts[t[1]][1],d,b
 labels=[]; ds=[]; z,d,j=allD(root); labels.append(z); ds.append(d)
 z,d,j=allD(j); labels.append(z); ds.append(d)
 ws,j=imp(j); ps,j=imp(j); exroot=j
 z,d,j=exD(j); labels.append(z); ds.append(d)
 z,d,j=exD(j); labels.append(z); ds.append(d)
 wt,j=both(j); pt,union=both(j)
 z,d,j=allD(union); labels.append(z); ds.append(d)
 z,d,j=allD(j); labels.append(z); ds.append(d)
 matrix=j; l,r=both(j); appT,disj=imp(l); assert imp(r)==[disj,appT]
 nr,appS=imp(disj); appR,f=imp(nr); assert f==false
 assert labels==expected_labels
 return {'U':root,'labels':labels,'domains':ds,'WellS':ws,'PS':ps,'Existential':exroot,'WellT':wt,'PT':pt,'Union':union,'Matrix':matrix,'AppT':appT,'AppR':appR,'AppS':appS}
newparts=extract_u(source,13199,[24,25,26,27,28,29]); oldparts=extract_u(old,18676,[40,41,42,43,6,7])
assert newparts['AppT']==9893 and oldparts['AppT']==7446
oldA=parse(old,oldparts['AppT']); B=parse(source,newparts['AppT'])
# This constructs a local formula interface only. It is NOT proof-row renaming
# and does not establish the required outer U alpha steps.
def rename_free(a,m):
 if a[0]=='F':return a
 if a[0]=='R':return ('R',m.get(a[1],a[1]),m.get(a[2],a[2]))
 if a[0]=='I':return ('I',rename_free(a[1],m),rename_free(a[2],m))
 assert a[0]=='Q'; z,b=a[1:]; mm={x:y for x,y in m.items() if x!=z}
 assert all(y!=z for x,y in mm.items() if x in fv(b)),('capture',z,mm)
 return ('Q',z,rename_free(b,mm))
A=rename_free(oldA,{42:26,6:28,7:29}); assert fv(oldA)=={1,42,6,7}; assert fv(A)==fv(B)=={1,26,28,29}
start=time.monotonic(); steps=Counter(); out=H/'native-actual-c2-u-output-app-certificate.json'
try:
 f,r=align(A,B); assert nodes[f][2]==I(enc(A),enc(B)); assert nodes[r][2]==I(enc(B),enc(A))
 added=[export('fixedUOutputAppToActualC2UOutputApp',(),f,[list(p) for p in sorted(required(f))]),export('actualC2UOutputAppToFixedUOutputApp',(),r,[list(p) for p in sorted(required(r))])]
 for s in added:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in s['disequalities'])
 cert={**base,'format':'native-actual-c2-u-output-app-v1','templates':prefix['templates']+added,'roots':[s['name'] for s in added],
  'parent_certificate_sha256':INPUTS['parent'][1],'source_sha256':INPUTS['source'][1],'old_witness_sha256':INPUTS['old'][1],
  'definitions':{'fixed_App26_28_29':enc(A),'actual_C2_U_App26_28_29':enc(B)},
  'source_interfaces':{'old':oldparts,'actual':newparts,'formula_only_free_role_alignment':{'42':26,'6':28,'7':29}},
  'meaning':'Two closed native directions for the directly consumed output App atom of literal C2 U. Old fixed-layout formula has the same free labels 26,28,29 as the actual formula. All internal binder/probe changes are paid. This does not prove old U outer binder conversion, P conversion, union closure or full U.'}
 p=INPUTS['reader'][0]; body=[]
 for st in ast.parse(p.read_text(encoding='utf-8')).body:
  if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(p)}; exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env); replay=env['ns']['replay']
 done,sizes,depths,counts=replay(cert); assert len(done)==99 and not counts.get('CODE_ALIAS_R00',0)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode(); assert len(raw)<3*1048576
 negatives=[]
 for mode in ('wrong_output','drop_guard','open_HYP','self_MP','wrong_GEN','wrong_probe_import'):
  assert time.monotonic()-start<25; bad=copy.deepcopy(cert); sc=bad['templates'][-2]
  if mode=='wrong_output':sc['output']=enc(B)
  elif mode=='drop_guard':del sc['disequalities'][0]
  elif mode=='open_HYP':sc['proof'][0]['rule']='HYP'
  elif mode=='self_MP':
   j=next(j for j,row in enumerate(sc['proof']) if row['rule']=='MP'); sc['proof'][j]['args'][0]=j
  elif mode=='wrong_GEN':
   row=next(row for row in sc['proof'] if row['rule']=='GEN'); row['args'][0]=numeral(26)
  else:
   row=next(row for row in sc['proof'] if row['rule']=='CALL' and row['args'][0]=='neighborhoodProbe100To4096'); row['args'][0]='neighborhoodProbe4096To100'
  try:replay(bad)
  except (AssertionError,KeyError,IndexError):negatives.append(mode)
  else:raise AssertionError(('accepted negative',mode))
 assert time.monotonic()-start<25
 with out.open('xb') as dst:dst.write(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps),'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in added},'negative_controls':negatives,'old_interface':oldparts,'actual_interface':newparts,'source_pins':{k:v[1] for k,v in INPUTS.items()},'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except (AssertionError,RecursionError) as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_STOP_NO_ACCEPTED_CERTIFICATE','error':str(e),'seconds':time.monotonic()-start,'nodes':len(nodes),'terms':len(terms),'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
with (H/'native-actual-c2-u-output-app-generation.json').open('x',encoding='utf-8') as dst:dst.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
