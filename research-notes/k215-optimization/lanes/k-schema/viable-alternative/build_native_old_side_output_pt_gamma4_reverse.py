"""Fresh exact reverse old-side output-PT Gamma4. No forward proof is inverted."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
TASK_SELF=Path(__file__).resolve();TASK_HOME=TASK_SELF.parent;WORK=TASK_HOME.parents[2]
EP=WORK/'lanes/equality-seed/full-q-n-calculus';MP=WORK/'lanes/logical-basis/bb195-metatheory'
TASK_START=time.monotonic();INPUTS={}
def pinned(p,h):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==h
 INPUTS[str(p.relative_to(WORK)).replace('\\','/')]={'sha256':h,'bytes':len(raw)};return raw
PLAN='489818489c6d405f931e8b4d2f6a8a9d122a6431d12a263bf4d4a48dd462fac4';MAN='5dc099551700950763d9968252c9a35aae906094a5b9e3ca7ce5705aa75056ce';INTAKE='e010601d57fdcd73ce3fa4dd556e5835cfb06c8984f5ab3914f003ce39fa0371'
pinned(MP/'old-side-u-current-assembly-plan-v4.txt',PLAN);pinned(MP/'old-side-u-current-source-manifest-v4.json',MAN);pinned(MP/'old-side-u-current-source-intake-v3.json',INTAKE)
seed=EP/'build_native_whole_u_bound_alpha_attempt.py';SEED='802c1b3274af02d22c49939f1a688fa4475752365d696ccc7c464752ac259ead'
raw=pinned(seed,SEED);__file__=str(seed);exec(compile(raw.decode().split('SIDE=sys.argv[1]')[0],str(seed),'exec'),globals());__file__=str(TASK_SELF)
start=TASK_START
# Pin every authoring source loaded by the unchanged bounded seed.
for path,sha in [(EP/'build_native_c2_gamma1_outer_alpha.py','b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78'),(MP/'native-atom-alpha.py','903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'),(TASK_HOME/'build_native_recursive_example.py','03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'),(MP/'build-native-empty-row-supported-well.py','560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'),(TASK_HOME/'build_native_actual_c2_constant_edge.py','ad1034463d7b92b37c50ee87891ea31c155fcc04196c5c1e8ace48b57ad63495'),(TASK_HOME/'native-neighborhood-probe-change-certificate.json',PIN)]:pinned(path,sha)
SP='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6';WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
sp=json.loads(pinned(EP/'native-whole-c2-u-specialization22-to27-linked-certificate.json',SP));w=json.loads(pinned(TASK_HOME/'native-c1-whole-witness-coordinate-certificate.json',WP))
def sourceops(c):
 tt=c['terms'];f=tt.index(['NUM',1])
 def ar(j):assert tt[j][0]=='I';return tt[j][1:]
 def bo(j):a,z=ar(j);assert z==f;a,b=ar(a);b,z=ar(b);assert z==f;return a,b
 def ad(j,z):assert tt[j][0]=='Q'and tt[tt[j][1]]==['NUM',z];return ar(tt[j][2])
 def ex(j,z):q,zf=ar(j);assert zf==f and tt[q][0]=='Q'and tt[tt[q][1]]==['NUM',z];b,zf=ar(tt[q][2]);assert zf==f;return bo(b)
 return ar,bo,ad,ex
si,sb,sa,se=sourceops(sp);wi,wb,wa,we=sourceops(w)
old2,_=si(sp['definitions']['CaptureSafeFree27Instance']);assert old2==4047
wr=next(s for s in w['templates']if s['name']==w['roots'][0]);_,j=wi(wr['output']);_,j=we(j,27);typed,_=we(j,28);_,j=wb(typed);_,j=wb(j);_,j=wb(j);old1,_=wb(j);assert old1==18676
def output_pt(u,ar,bo,ad,ex):
 _,j=ad(u,40);_,j=ad(j,41);_,j=ar(j);ps,j=ar(j)
 _,j=ex(j,42);_,j=ex(j,43);well,j=bo(j);pt,union=bo(j)
 return pt,ps,well,union
pt2,ps2,well2,union2=output_pt(old2,si,sb,sa,se);pt1,ps1,well1,union1=output_pt(old1,wi,wb,wa,we)
assert(pt1,pt2,ps1,ps2)==(7457,1111,7436,1071)
def p0(p,support,ar,ad):
 _,j=ad(p,17);_,j=ad(j,support);_,j=ar(j);_,tail=ar(j);return tail
p01=p0(pt1,21,wi,wa);p02=p0(pt2,20,si,sa);assert(p01,p02)==(7385,1065)
def clauses(j,bo):
 out=[]
 for _ in range(10):a,j=bo(j);out.append(a)
 return out+[j]
ca=clauses(p01,wb);cb=clauses(p02,sb);assert(ca[4],cb[4])==(6798,478)
A=parse(w,ca[4]);B=parse(sp,cb[4]);assert fv(A)==fv(B)=={1,17}
assert fv(parse(w,pt1))==fv(parse(sp,pt2))=={1,42}
# Direct complete semantic source decoding, kept separate from proof rules.
opfile=TASK_HOME/'review_c3_cycle_p0_gamma4.py';opraw=pinned(opfile,'1348ea3f67bc9d010f64f50f75555a95aeb19575f798ed0f39dec4eec697b965')
cls=next(z for z in ast.parse(opraw.decode('utf-8-sig')).body if isinstance(z,ast.ClassDef)and z.name=='Ops');opns={};exec(compile(ast.Module(body=[cls],type_ignores=[]),str(opfile),'exec'),opns)
shapeA=opns['Ops'](w).gamma4(ca[4],17,(27,28,6,7),100);shapeB=opns['Ops'](sp).gamma4(cb[4],17,(22,23,6,7),100)
# Check the selected witness changes lexically, including absence of capture.
def ie(a):assert a[0]=='I'and a[2]==('F',);q=a[1];assert q[0]=='Q';z=q[1];b=q[2];assert b[0]=='I'and b[2]==('F',);return z,b[1]
def ib(a):x,f=a[1:];assert a[0]=='I'and f==('F',);aa,nb=x[1:];assert x[0]=='I'and nb[0]=='I'and nb[2]==('F',);return aa,nb[1]
za,bodya=ie(A);assert za==27 and 22 not in labs(bodya)
first=subst(bodya,27,22);dr,inner=ib(first);zb,bodyb=ie(inner);assert zb==28 and 23 not in labs(bodyb)
second=subst(bodyb,28,23);aligned=('I',('Q',22,('I',aa(dr,('I',('Q',23,('I',second,('F',))),('F',))),('F',))),('F',))
assert aligned==B
steps.clear();out=align_one(A,B);assert nodes[out][2]==I(enc(A),enc(B))and not nodes[out][3]
assert steps['changed_binder']==2
name='oldSideOutputPTGamma4C1ToSpecializedC2';added=[export(name,(),out,[list(p)for p in sorted(required(out))])]
POS={'source_U':18676,'target_U':4047,'source_output_PT':7457,'target_output_PT':1111,'source_P0':7385,'target_P0':1065,'clause_index':4,'source_clause':6798,'target_clause':478}
cert={**base,'format':'native-old-side-output-pt-gamma4-reverse-v1','templates':prefix['templates']+added,'roots':[name],'parent_certificate_sha256':PIN,'source_specialization_sha256':SP,'C1_witness_sha256':WP,'source_plan_sha256':PLAN,'source_manifest_sha256':MAN,'source_intake_sha256':INTAKE,'source_positions':POS,'definitions':{'SourceC1Gamma4':enc(A),'TargetSpecializedC2Gamma4':enc(B)},'meaning':'Fresh closed reverse fifth-clause proof C1 Gamma4_6798 -> specialized-C2 Gamma4_478, recovered from actual outputPT7457/1111. No forward implication is inverted. Same free1,17; witnesses27/28 ->22/23 paid by native alpha. No reverseP0/PT/U claim.','authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'seconds':25,'bytes':3145728}}
cert['terms']=copy.deepcopy(cert['terms']);expected_defs=copy.deepcopy(cert['definitions'])
reader=MP/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rraw=pinned(reader,RP);rb=[]
for st in ast.parse(rraw.decode()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
def checked(c,native=True):
 assert time.monotonic()-TASK_START<25 and len(c['terms'])<=50000
 assert c['parent_certificate_sha256']==PIN and c['templates'][:97]==prefix['templates']and c['terms'][:len(prefix['terms'])]==prefix['terms']
 assert c['source_specialization_sha256']==SP and c['C1_witness_sha256']==WP and c['source_positions']==POS and c['definitions']==expected_defs
 assert(c['source_plan_sha256'],c['source_manifest_sha256'],c['source_intake_sha256'])==(PLAN,MAN,INTAKE)
 rr=c['templates'][-1];assert c['roots']==[name]and rr['name']==name and not rr['parameters']and not rr['guards']
 assert c['terms'][rr['output']]==['I',expected_defs['SourceC1Gamma4'],expected_defs['TargetSpecializedC2Gamma4']]
 assert all(c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]for x,y in rr['disequalities'])
 if native:
  result=replay(c);assert not result[3].get('CODE_ALIAS_R00',0);return result
result=checked(cert);neg=[]
def reject(label,edit,direct=False):
 bad=copy.deepcopy(cert);edit(bad)
 try:replay(bad)if direct else checked(bad)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(label)
 else:raise AssertionError(('invalid reverse leaf accepted',label))
for n in(0,len(added[0]['disequalities'])//2,len(added[0]['disequalities'])-1):reject('missing guard '+str(n),lambda c,n=n:c['templates'][-1]['disequalities'].pop(n),True)
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
def selfmp(c):
 j=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');c['templates'][-1]['proof'][j]['args'][0]=j
reject('self MP',selfmp,True)
reject('wrong GEN',lambda c:next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN')['args'].__setitem__(0,c['terms'].index(['NUM',17])),True)
reject('unpaid substitution rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','SUBST'),True)
def reverse(c):
 c['terms'].append(['I',expected_defs['TargetSpecializedC2Gamma4'],expected_defs['SourceC1Gamma4']]);c['templates'][-1]['output']=len(c['terms'])-1
reject('forward direction substituted',reverse,True)
reject('unconditional target',lambda c:c['templates'][-1].__setitem__('output',expected_defs['TargetSpecializedC2Gamma4']))
reject('wrong source clause',lambda c:c['source_positions'].__setitem__('source_clause',478))
reject('wrong target clause',lambda c:c['source_positions'].__setitem__('target_clause',6798))
reject('wrong outputPT origin',lambda c:c['source_positions'].__setitem__('source_output_PT',7436))
reject('different source matrix',lambda c:c['definitions'].__setitem__('SourceC1Gamma4',expected_defs['TargetSpecializedC2Gamma4']))
reject('wrong source pin',lambda c:c.__setitem__('source_specialization_sha256','0'*64))
reject('altered inherited axiom',lambda c:c['templates'][0].__setitem__('output',expected_defs['SourceC1Gamma4']))
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and len(terms)<=50000 and len(nodes)<=50000 and time.monotonic()-TASK_START<25
filename='native-old-side-output-pt-gamma4-reverse-certificate.json'
with(TASK_HOME/filename).open('xb')as f:f.write(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_REVERSE_GAMMA4_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(TASK_SELF.read_bytes()).hexdigest(),'source_positions':POS,'free_labels':[1,17],'enclosing_PT_free_labels':[1,42],'source_shape':shapeA,'target_shape':shapeB,'selected_witness_changes':[[27,22],[28,23]],'capture_events':[],'align_steps':dict(steps),'templates':len(result[0]),'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'serialized_terms':len(cert['terms']),'authoring_nodes':len(nodes),'bytes':len(raw),'negative_controls':neg,'seconds':time.monotonic()-TASK_START,'inputs':INPUTS,'scope':'Only exact fifth reverse outputPT P0 clause. No reverseP0, wholePT, oldU, X0 or kernel claim.'}
with(TASK_HOME/'native-old-side-output-pt-gamma4-reverse-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='inputs'},indent=2))
