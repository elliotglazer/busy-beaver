"""Exact forward output-PT Gamma4, with paid native binder/probe conversion."""
from pathlib import Path
import ast,hashlib,json,time,copy
H=Path(__file__).resolve().parent
p=H/'build_native_u_ps_gamma4_reverse.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='196057688cf34a478e646c1e8eec00665d31eda2c0d2ae9effcc4c831f0641af'
# Authoring scaffold only, before any former proof construction/export.
exec(compile(p.read_text(encoding='utf-8-sig').split('\ntry:\n')[0],str(p),'exec'),globals())
START=time.monotonic();start=START
M=W/'lanes/logical-basis/bb195-metatheory'
INTAKEPIN='0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af'
UPIN='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'
def exactload(path,pin):
 raw=path.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
intake=exactload(M/'forward-output-pt-exact-intake.json',INTAKEPIN)
U=exactload(H/'native-old-u-four-outer-linked-certificate.json',UPIN)
np=pfields(source,13164);op=pfields(U,1214)
assert np['labels']==[28,29] and np['P0']==13158 and np['Gamma'][4]==12722
assert op['labels']==[17,20] and parse(U,op['P0'])==parse(old,7385)
assert parse(U,U['definitions']['AlignedOldPT'])==parse(U,1214)==subst(parse(old,7457),42,26)
assert fv(parse(U,1214))==fv(parse(source,13164))=={1,26}
# Recover the output PT inside the exact U existential consequent.
ts=source['terms'];false=next(j for j,t in enumerate(ts)if t==['NUM',1])
def impj(j):assert ts[j][0]=='I';return ts[j][1:]
def andj(j):a,f=impj(j);assert f==false;a,n=impj(a);b,f=impj(n);assert f==false;return a,b
def exj(j,z):q,f=impj(j);assert f==false and ts[q][0]=='Q'and ts[ts[q][1]]==['NUM',z];b,f=impj(ts[q][2]);assert f==false;return b
j=13199
for z in(24,25):assert ts[j][0]=='Q'and ts[ts[j][1]]==['NUM',z];_,j=impj(ts[j][2])
_,j=impj(j);ps,j=impj(j);assert ps==12236
_,j=andj(exj(j,26));_,j=andj(exj(j,27));well,j=andj(j);pt,union=andj(j);assert pt==13164
A=subst(parse(U,op['Gamma'][4]),17,28);B=parse(source,12722)
whole=subst(parse(U,op['P0']),17,28);j=whole
for _ in range(4):_,j=both_ast(j)
assert both_ast(j)[0]==A==subst(parse(old,6798),17,28)
assert fv(A)==fv(B)=={1,28}
assert parse(intake,intake['clauses'][4]['old_common_conjunct'])==A and parse(intake,intake['clauses'][4]['actual_conjunct'])==B
assert parse(intake,intake['roots']['old_common_P0'])==whole and intake['whole_capture_events']==[[17,28,28,101]] and intake['clauses'][4]['capture_events']==[]
try:
 proof=align_one(A,B);assert nodes[proof][2]==I(enc(A),enc(B))
 sc=export('oldOutputPTGamma4At28ToActual12722',(),proof,[list(x)for x in sorted(required(proof))])
 assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1]for a,b in sc['disequalities'])
 cert={**base,'format':'native-u-output-pt-gamma4-forward-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':INPUTS['parent'][1],'old_witness_sha256':INPUTS['old'][1],'definition_source_sha256':INPUTS['source'][1],'paid_outer_U_sha256':UPIN,'PT_intake_sha256':INTAKEPIN,'actual_U_PT_P0_Gamma4':[13199,13164,13158,12722],'old_U_PT_P0_Gamma4':[18676,7457,7385,6798],'paid_old_PT':1214,'whole_matrix_substitution':[17,28],'definitions':{'OldOutputPTGamma4At28':enc(A),'ActualOutputPTGamma4_12722':enc(B)},'authoring_caps':{'terms':50000,'proof_nodes':50000,'seconds':25,'artifact_bytes':3*1048576},'meaning':'Exact fifth conjunct of whole capture-safe S(old output-PT P0_7385,17,28) implies literal output-PT Gamma4_12722. All alpha/probe changes paid by actual native rows. No outer P alpha, other clause, whole PT/U, or kernel claim.'}
 rp=INPUTS['reader'][0];rb=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(rp)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay']
 def checked(c):
  assert c['templates'][:97]==prefix['templates'] and c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['roots']==['oldOutputPTGamma4At28ToActual12722']and c['actual_U_PT_P0_Gamma4']==[13199,13164,13158,12722]
  assert c['paid_old_PT']==1214 and c['whole_matrix_substitution']==[17,28]and c['paid_outer_U_sha256']==UPIN and c['PT_intake_sha256']==INTAKEPIN
  assert c['definitions']=={'OldOutputPTGamma4At28':enc(A),'ActualOutputPTGamma4_12722':enc(B)} and c['templates'][-1]['output']==I(enc(A),enc(B))
  done,sizes,depths,counts=replay(c);assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
  return done,sizes,depths,counts
 done,sizes,depths,counts=checked(cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<=3*1048576,('artifact cap',len(raw))
 negative=[]
 for mode in('reverse','false','PS_scope','shallow_scope','paid_PT_wrong','whole_substitution_wrong','HYP','SUBST','self_MP','forward_GEN','guard_first','guard_middle','guard_last','wrong_probe'):
  assert time.monotonic()-START<25;c=copy.deepcopy(cert);s=c['templates'][-1]
  if mode=='reverse':s['output']=I(enc(B),enc(A))
  elif mode=='false':s['output']=F
  elif mode=='PS_scope':c['actual_U_PT_P0_Gamma4']=[13199,12236,12230,11794]
  elif mode=='shallow_scope':c['actual_U_PT_P0_Gamma4']=[13199,11490,11484,11048]
  elif mode=='paid_PT_wrong':c['paid_old_PT']=1163
  elif mode=='whole_substitution_wrong':c['whole_matrix_substitution']=[17,26]
  elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
  elif mode=='self_MP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='forward_GEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  elif mode.startswith('guard_'):j={'guard_first':0,'guard_middle':len(s['disequalities'])//2,'guard_last':len(s['disequalities'])-1}[mode];del s['disequalities'][j]
  else:
   r=next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe100To4096');r['args'][0]='neighborhoodProbe4096To100'
  try:checked(c)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(mode)
  else:raise AssertionError(('negative accepted',mode))
 assert time.monotonic()-START<25 and len(terms)<50000 and len(nodes)<50000
 with(H/'native-u-output-pt-gamma4-forward-certificate.json').open('xb')as f:f.write(raw)
 report={'utc':__import__('datetime').datetime.now(__import__('datetime').timezone.utc).isoformat(),'status':'FORWARD_OUTPUT_PT_GAMMA4_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'root_rows':len(sc['proof']),'root_guards':len(sc['disequalities']),'tree_nodes':sizes[sc['name']],'tree_depth':depths[sc['name']],'actual_U_PT_P0_Gamma4':[13199,13164,13158,12722],'paid_old_PT':1214,'old_raw_Gamma4':6798,'output_free_labels':[1,28],'negative_controls':negative,'scope':cert['meaning']}
except(AssertionError,RecursionError)as ex:
 report={'status':'BOUNDED_STOP_NO_FORWARD_PT_GAMMA4_CERTIFICATE','error':str(ex),'error_type':type(ex).__name__}
report.update({'seconds':time.monotonic()-START,'terms':len(terms),'nodes':len(nodes),'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})
with(H/'native-u-output-pt-gamma4-forward-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
