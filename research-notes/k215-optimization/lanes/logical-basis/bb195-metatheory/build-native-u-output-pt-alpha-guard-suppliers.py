"""Separate bounded native suppliers for forward output PT principal alpha/guards."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys
H=Path(__file__).resolve().parent;W=H.parents[2];QDIR=W/'lanes/q-machine/viable-alternative';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
seed=QDIR/'build_native_u_ps_gamma4_reverse.py';SEEDPIN='196057688cf34a478e646c1e8eec00665d31eda2c0d2ae9effcc4c831f0641af';assert hashlib.sha256(seed.read_bytes()).hexdigest()==SEEDPIN
g={'__file__':str(seed)};exec(compile(seed.read_text(encoding='utf-8-sig').split('\ntry:\n')[0],str(seed),'exec'),g)
g['start']=START;g['START']=START;g['steps'].clear()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
UPIN='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';IPIN='0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af'
u=load(QDIR/'native-old-u-four-outer-linked-certificate.json',UPIN);intake=load(H/'forward-output-pt-exact-intake.json',IPIN);source=g['source'];witness=g['old'];parse=g['parse'];subst=g['subst'];fv=g['fv'];enc=g['enc'];I=g['I'];nodes=g['nodes'];terms=g['terms']
Original=parse(u,u['definitions']['AlignedOldPT']);actual=parse(source,13164)
assert Original==parse(u,1214)==subst(parse(witness,7457),42,26)and fv(Original)==fv(actual)=={1,26}
assert Original[:2]==('Q',17)
First=('Q',28,subst(Original[2],17,28));domain,q20=First[2][1:];assert q20[:2]==('Q',20)
q29=('Q',29,subst(q20[2],20,29));Final=('Q',28,('I',domain,q29))
def fields(a):
 out=[]
 for z in(28,29):assert a[:2]==('Q',z)and a[2][0]=='I';d,a=a[2][1:];out.append(d)
 assert a[0]=='I';w,a=a[1:];assert a[0]=='I';s,p=a[1:];return out+[w,s,p]
of,nf=fields(Final),fields(actual);common=subst(parse(witness,7385),17,28)
assert of[-1]==common and common==subst(common,20,29)and nf[-1]==parse(source,13158)
assert nf[2]==parse(source,10037)and nf[3]==parse(source,12423)
assert Final==parse(intake,intake['roots']['proposed_outer_aligned_old_PT_UNPROVED'])and common==parse(intake,intake['roots']['old_common_P0'])
assert intake['whole_capture_events']==[[17,28,28,101]]
j=common
for _ in range(5):_,j=g['both_ast'](j)
g5,_=g['both_ast'](j);assert g5[:2]==('Q',101)
j=common
for _ in range(10):_,j=g['both_ast'](j)
assert j[:2]==('Q',24);_,j=j[2][1:];assert j[:2]==('Q',25);_,j=j[2][1:];assert j[0]=='I'and j[2][:2]==('Q',26)
kind=sys.argv[1];assert kind in('outer','subset','well')
if kind=='outer':A,B=Original,Final;name='oldOutputPT17_20ToAligned28_29';defs=['ExactUAlignedOldPT1214','MatrixAlignedOldPT28_29']
elif kind=='subset':A,B=nf[3],of[3];name='actualOutputPTSubset12423ToOldAligned';defs=['ActualOutputPTSubset12423','OldAlignedOutputPTSubset']
else:A,B=nf[2],of[2];name='actualWell10037ToOldWell28Support29';defs=['ActualWell10037','OldWell28Support29']
try:
 if kind=='outer':
  f,_=g['Alpha'](Original[2],17,28);assert nodes[f][2]==I(enc(Original),enc(First))
  a,_=g['Alpha'](q20[2],20,29);assert nodes[a][2]==I(enc(q20),enc(q29))
  b=g['implication_map'](enc(domain),enc(q20),enc(domain),enc(q29),g['identity'](enc(domain)),a)
  c=g['lift'](g['numeral'](28),b);assert nodes[c][2]==I(enc(First),enc(Final))
  proof=g['compose'](f,c)
 else:proof=g['align_one'](A,B)
 assert nodes[proof][2]==I(enc(A),enc(B))
 sc=g['export'](name,(),proof,[list(p)for p in sorted(g['required'](proof))]);assert all(terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]for a,b in sc['disequalities'])
 dd=dict(zip(defs,[enc(A),enc(B)]))
 if kind=='outer':dd.update({'FirstOuter28PT':enc(First),'CommonCaptureSafeP0':enc(common)})
 cert={**g['base'],'format':'native-output-pt-alpha-guards-'+kind+'-v1','templates':g['prefix']['templates']+[sc],'roots':[name],'parent_certificate_sha256':g['INPUTS']['parent'][1],'whole_witness_sha256':g['INPUTS']['old'][1],'full_x0_sha256':g['INPUTS']['source'][1],'paid_outer_U_sha256':UPIN,'PT_intake_sha256':IPIN,'definitions':dd,'actual_PT_P0':[13164,13158],'paid_old_PT':1214,'raw_old_PT':7457,'whole_substitution':[17,28],'captured_Gamma5_object':[28,101],'meaning':'Actual finite '+kind+' supplier for forward output PT. Principal alpha runs old to aligned; guard suppliers run actual to old. No P0 premise or full PT/U result.','authoring_caps':{'terms':50000,'nodes':50000,'seconds':25,'bytes':3145728}}
 rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP;rb=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 re={'__file__':str(rp)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(rp),'exec'),re);replay=re['ns']['replay']
 done,_,_,counts=replay(cert);assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
 negative=[]
 for mode in('reverse','false','HYP','SUBST','selfMP','GEN_forward','first_guard','middle_guard','last_guard','wrong_principal_scope'):
  assert time.monotonic()-START<25;c=copy.deepcopy(cert);s=c['templates'][-1]
  if mode=='reverse':s['output']=I(enc(B),enc(A))
  elif mode=='false':s['output']=g['F']
  elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
  elif mode=='selfMP':k,r=next((k,r)for k,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=k
  elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  elif mode.endswith('_guard'):k={'first_guard':0,'middle_guard':len(s['disequalities'])//2,'last_guard':len(s['disequalities'])-1}[mode];del s['disequalities'][k]
  else:s['output']=I(enc(Original),enc(actual))
  try:replay(c)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(mode)
  else:raise AssertionError(('bad native accepted',mode))
 assert time.monotonic()-START<25 and len(terms)<50000 and len(nodes)<50000
 p=H/f'native-u-output-pt-{kind}-supplier-certificate.json';assert not p.exists();p.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'OUTPUT_PT_NATIVE_ALPHA_GUARD_PASS_PENDING_INDEPENDENT_REVIEW','kind':kind,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'root_rows':len(sc['proof']),'root_guards':len(sc['disequalities']),'negative_controls':negative,'seconds':time.monotonic()-START,'terms':len(terms),'nodes':len(nodes),'align_steps':dict(g['steps']),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'seed_sha256':SEEDPIN,'scope':cert['meaning']}
except(AssertionError,RecursionError)as ex:
 import traceback
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_STOP_NO_OUTPUT_PT_SUPPLIER','kind':kind,'error':str(ex),'trace':[(x.name,x.lineno)for x in traceback.extract_tb(ex.__traceback__)[-5:]],'seconds':time.monotonic()-START,'terms':len(terms),'nodes':len(nodes),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
p=H/f'native-u-output-pt-{kind}-supplier-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
