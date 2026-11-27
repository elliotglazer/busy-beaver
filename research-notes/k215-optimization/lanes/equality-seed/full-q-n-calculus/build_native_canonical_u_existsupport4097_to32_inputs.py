"""Exact reverse universal-alpha inputs for the selected canonical support Ex4097-to32."""
from pathlib import Path
import ast,copy,json,hashlib,time,sys
H=Path(__file__).resolve().parent
seed=H/'build_native_whole_u_bound_alpha_attempt.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='802c1b3274af02d22c49939f1a688fa4475752365d696ccc7c464752ac259ead';exec(compile(seed.read_text().split('SIDE=sys.argv[1]')[0],str(seed),'exec'),globals())
MODE=sys.argv[1];assert MODE in ('transport','target','source')
SPIN='234f572a69a89c2bd389bbc6c64834cfdd6dfbc5119cb3b8098a46778118a1f5';sp=load(H/'native-canonical-u-exist26-to31-linked-certificate.json',SPIN)
WHOLE=parse(sp,sp['definitions']['OutputWholeU']);assert WHOLE[0:2]==('Q',29)and WHOLE[2][0]=='I';DROW,R0=WHOLE[2][1:];assert R0[0:2]==('Q',30)and R0[2][0]=='I';DSUP,R1=R0[2][1:];assert R1[0]=='I';WELL,R2=R1[1:];assert R2[0]=='I';PS,EX31=R2[1:]
def both_ast(t):
 assert t[0]=='I'and t[2]==('F',);u=t[1];assert u[0]=='I';a,nb=u[1:];assert nb[0]=='I'and nb[2]==('F',);return a,nb[1]
assert EX31[0]=='I'and EX31[2]==('F',)and EX31[1][0:2]==('Q',31);nbody=EX31[1][2];assert nbody[0]=='I'and nbody[2]==('F',);DGRAPH,OLD_EX=both_ast(nbody[1])
assert OLD_EX[0]=='I'and OLD_EX[2]==('F',)and OLD_EX[1][0:2]==('Q',4097)
A=OLD_EX[1][2];B=subst(A,4097,32);NEW_EX=('I',('Q',32,B),('F',));newpayload=aa(DGRAPH,NEW_EX);NEW_EX31=('I',('Q',31,('I',newpayload,('F',))),('F',));OUTER=('Q',29,('I',DROW,('Q',30,('I',DSUP,('I',WELL,('I',PS,NEW_EX31))))))
assert fv(A)=={1,27,29,31,4097}and fv(B)=={1,27,29,31,32}and fv(WHOLE)==fv(OUTER)=={1,27}
start=time.monotonic();error=None;out=None
try:
 if MODE=='transport':
  tr=Transport(A,4097,32)[1];out=compose(ax('SYM',num(4097),num(32)),tr);expected=I(E(num(4097),num(32)),I(enc(B),enc(A)));name='canonicalExist4097To32ReverseTransport'
 elif MODE=='target':out=Vac(A,32);expected=I(enc(A),Q(num(32),enc(A)));name='canonicalExist4097To32OriginalBodyVacuity'
 else:out=Vac(B,4097);expected=I(enc(B),Q(num(4097),enc(B)));name='canonicalExist4097To32RenamedBodyVacuity'
 assert nodes[out][2]==expected and not nodes[out][3]
except(AssertionError,RecursionError)as e:error={'type':type(e).__name__,'message':str(e),'nodes':len(nodes),'terms':len(terms)}
report={'mode':MODE,'specialization_source_pin':SPIN,'obstruction':error,'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if out is not None:
 added=[export(name,(),out,[list(p)for p in sorted(required(out))])]
 cert={**base,'format':'native-canonical-u-existsupport4097-to32-'+MODE+'-v1','templates':prefix['templates']+added,'roots':[name],'definitions':{'OriginalNegatedPayload':enc(A),'RenamedNegatedPayload':enc(B),'OldExist4097':enc(OLD_EX),'NewExist32':enc(NEW_EX),'OuterExist31Before':enc(EX31),'OuterExist31After':enc(NEW_EX31),'GraphDomainUnchanged':enc(DGRAPH),'InputWholeU':enc(WHOLE),'OutputWholeU':enc(OUTER),'DrowUnchanged':enc(DROW),'DsupportUnchanged':enc(DSUP),'InputWellUnchanged':enc(WELL),'InputPSUnchanged':enc(PS)},'specialization_source_pin':SPIN,'parent_certificate_sha256':PIN,'meaning':'One actual closed native input for reverse Q-alpha on the same original/renamed negated payload pair, yielding forward Ex4097-to32 only after paid contraposition. Surrounding input P/Well/domain fields stay literal. No inverse-substitution identity is assumed.'}
 p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay'];done,sz,dp,ct=replay(cert);assert not ct.get('CODE_ALIAS_R00',0);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
 if len(raw)<3*1048576:
  negative=[]
  for mode in ('delete_guard','open_hypothesis','future_mp','wrong_output','wrong_gen'):
   bad=copy.deepcopy(cert);root=bad['templates'][-1]
   if mode=='delete_guard':del root['disequalities'][0]
   elif mode=='open_hypothesis':root['proof'][0]['rule']='HYP'
   elif mode=='future_mp':
    j=next(j for j,r in enumerate(root['proof'])if r['rule']=='MP');root['proof'][j]['args'][0]=j
   elif mode=='wrong_output':root['output']=enc(OUTER)
   else:
    j=next(j for j,r in enumerate(root['proof'])if r['rule']=='GEN');root['proof'][j]['args'][0]=F if root['proof'][j]['args'][0]!=F else ZERO
   try:replay(bad)
   except(AssertionError,KeyError,IndexError):negative.append(mode)
   else:raise AssertionError(('accepted corruption',mode))
  assert time.monotonic()-start<25
  filename='native-canonical-u-existsupport4097-to32-'+MODE+'-certificate.json'
  with(H/filename).open('xb')as f:f.write(raw)
  report.update({'status':'NATIVE_COMPONENT_PASS_PENDING_INDEPENDENT_REVIEW','certificate':filename,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'negative_controls':negative,'tree_nodes':sz[name],'tree_depth':dp[name],'seconds':time.monotonic()-start})
 else:report.update({'status':'BOUNDED_STOP_ARTIFACT_CAP','proposed_bytes':len(raw),'root_rows':len(added[0]['proof'])})
else:report['status']='BOUNDED_STOP_COMPONENT_UNPROVED'
with(H/('canonical-u-existsupport4097-to32-'+MODE+'-generation.json')).open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
