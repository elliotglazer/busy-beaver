"""Bounded union conversion consuming the exact output-App proof."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent
seed=H/'build_native_actual_c2_u_output_app.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='36d861688dfbb79dbc1dce25c95ae5081e603d791bb17da829d963d0ea9c7bf7'
body=[]
for st in ast.parse(seed.read_text()).body:
 if isinstance(st,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='source' for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
# Retain the same fixed finite parent and all exact old proof rows.
cp=H/'native-actual-c2-u-output-app-certificate.json';CP='ed7f0a1552ffc268450464390b051bd770177cedac96fece355146222cb81adc'
assert hashlib.sha256(cp.read_bytes()).hexdigest()==CP
base=json.loads(cp.read_text());prefix=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
# Same 50,000-term/25,000-proof-node budget used for the accepted C2 Range.
def T(k,*a):
 z=(k,*a)
 if z not in ix:
  assert len(terms)<50000,'term cap50000';ix[z]=len(terms);terms.append(list(z))
 return ix[z]
source=load('source');old=load('old')
for st in ast.parse(seed.read_text()).body:
 if isinstance(st,ast.FunctionDef) and st.name in ('extract_u','rename_free'):
  exec(compile(ast.Module(body=[st],type_ignores=[]),str(seed),'exec'),globals())
np=extract_u(source,13199,[24,25,26,27,28,29]);op=extract_u(old,18676,[40,41,42,43,6,7])
A=rename_free(parse(old,op['Union']),{40:24,42:26}); B=parse(source,np['Union'])
assert fv(A)==fv(B)=={1,22,24,26}
localA=parse(base,base['definitions']['fixed_App26_28_29']);localB=parse(base,base['definitions']['actual_C2_U_App26_28_29'])
oldalign=align
@lru_cache(None)
def align(a,b):
 if a==localA and b==localB:
  steps['paid_output_app_call']+=1
  return call('fixedUOutputAppToActualC2UOutputApp'),call('actualC2UOutputAppToFixedUOutputApp')
 return oldalign(a,b)
start=time.monotonic();steps=Counter()
try:
 f,r=align(A,B);assert nodes[f][2]==I(enc(A),enc(B));assert nodes[r][2]==I(enc(B),enc(A))
 added=[export('fixedUnion22_24_26ToActualC2Union',(),f,[list(p)for p in sorted(required(f))])]
 for s in added:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1]for a,b in s['disequalities'])
 cert={**base,'format':'native-actual-c2-u-union-v1','templates':prefix['templates']+added,'roots':[s['name']for s in added],
  'parent_certificate_sha256':CP,'definitions':{'fixed_Union22_24_26':enc(A),'actual_C2_Union13175':enc(B)},
  'meaning':'Closed forward native union conversion at identical free rows22,24,26, with paid member alpha6/7 to28/29 and all local domains/Apps. Inherits exact pending output-App proof. No P, surrounding relation-binder alpha, whole U, or generic free substitution claim.'}
 p=INPUTS['reader'][0]; rb=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env)
 done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576,('artifact cap',len(raw))
 assert time.monotonic()-start<25
 out=H/'native-actual-c2-u-union-certificate.json'
 with out.open('xb')as dst:dst.write(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps),'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]}for s in added},'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except(AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_STOP_NO_UNION_CERTIFICATE','error':str(e),'seconds':time.monotonic()-start,'nodes':len(nodes),'terms':len(terms),'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
with(H/'native-actual-c2-u-union-generation.json').open('x',encoding='utf-8')as dst:dst.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
