"""Bounded actual native source-vacuity input for support20-to21 Alpha."""
from pathlib import Path
import ast,copy,hashlib,json,time
from datetime import datetime,timezone
HERE=Path(__file__).resolve().parent
seed=HERE/'build-native-old-side-ps-gamma4-forward.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='142bc9d9355aefd3f6e1131c7b9adaefb9232ba3aa9808b6ff3355af7a4469f6'
text=seed.read_text(encoding='utf-8-sig');marker='\nstart=time.monotonic();steps.clear()';assert text.count(marker)==1
exec(compile(text.split(marker)[0],str(seed),'exec'),globals())
start=time.monotonic();steps.clear();failure=None;out=None
assert sp['terms'][1069][0]=='Q'and sp['terms'][sp['terms'][1069][1]]==['NUM',20]and sp['terms'][1069][2]==1068
C=parse(sp,1068);CP=subst(C,20,21);P0=parse(sp,p02)
assert fv(C)=={1,17,20,40}and fv(CP)=={1,17,21,40}and 21 not in fv(C)and 20 not in labs(CP)
assert 20 not in labs(P0)and subst(P0,20,21)==P0
old_mark=mark
def mark(s):
 assert time.monotonic()-start<15,'bounded authoring time cap'
 old_mark(s)
try:
 out=Vac(C,21)
 assert nodes[out][2]==I(enc(C),Q(num(21),enc(C)))and not nodes[out][3]
 assert branches['V_same_binder']>=8 and branches['Alpha_main']>=8
except(AssertionError,RecursionError)as err:failure={'stage':'native authoring','type':type(err).__name__,'message':str(err)}
report={'utc':datetime.now(timezone.utc).isoformat(),'source_specialization':SP,'C1_witness':WP,'source_PS':1071,'selected_Q20':1069,'source_body':1068,'source_body_free':sorted(fv(C)),'target_body_free':sorted(fv(CP)),'unchanged_P0':1065,'target_body_has_no_label20':True,'terms':len(terms),'nodes':len(nodes),'branches':dict(branches),'error':failure,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if out is not None:
 name='oldSidePSSupport20To21SourceVacuity';added=[export(name,(),out,[list(p)for p in sorted(required(out))])]
 cert={**base,'format':'native-old-side-ps-support20-to21-source-vacuity-v1','templates':prefix['templates']+added,'roots':[name],'source_specialization_sha256':SP,'C1_witness_sha256':WP,'parent_certificate_sha256':PIN,'definitions':{'SourceBody':enc(C),'TargetBody':enc(CP),'UnchangedSourceP0':enc(P0),'SourcePS':enc(parse(sp,ps2)),'TargetC1PS':enc(parse(w,ps1))},'source_positions':{'source_PS':1071,'selected_Q20':1069,'source_body':1068,'unchanged_source_P0':1065,'target_PS':7436},'meaning':'Closed native C1068 -> Q21 C1068. Actual recursively emitted R-only Vac proof, including genuine same-binder cases inside P0 and paid Alpha/retract steps. No whole-label-absence rule, conditional transport, quantified support alpha or fullPS theorem is claimed.'}
 assert cert['templates'][:97]==prefix['templates']and cert['terms'][:len(prefix['terms'])]==prefix['terms']
 cert['terms']=copy.deepcopy(cert['terms']);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
 if len(raw)>=3*1048576:failure={'stage':'artifact','type':'cap','message':'3MiB artifact cap','proposed_bytes':len(raw)};out=None
 if out is not None:
  reader=OWN/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
  for st in ast.parse(reader.read_text()).body:
   if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
   rb.append(st)
  env={'__file__':str(reader)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done,sz,dep,ct=replay(cert);assert not ct.get('CODE_ALIAS_R00',0)
  negative=[]
  for mode in('representative_guard','open_HYP','self_MP','wrong_GEN','semantic_vacuity_rule','wrong_binder','unconditional_target','target_vacuity_overclaim','support_alpha_overclaim'):
   assert time.monotonic()-start<25
   bad=copy.deepcopy(cert);r=bad['templates'][-1]
   if mode=='representative_guard':r['disequalities'].pop(len(r['disequalities'])//2)
   elif mode=='open_HYP':r['proof'][0]['rule']='HYP'
   elif mode=='self_MP':
    j=next(j for j,p in enumerate(r['proof'])if p['rule']=='MP');r['proof'][j]['args'][0]=j
   elif mode=='wrong_GEN':next(p for p in r['proof']if p['rule']=='GEN')['args'][0]=num(40)
   elif mode=='semantic_vacuity_rule':r['proof'][0]['rule']='FREE_VARIABLE_ABSENT'
   elif mode=='wrong_binder':r['output']=I(enc(C),Q(num(20),enc(C)));bad['terms']=copy.deepcopy(terms)
   elif mode=='unconditional_target':r['output']=Q(num(21),enc(C));bad['terms']=copy.deepcopy(terms)
   elif mode=='target_vacuity_overclaim':r['output']=I(enc(CP),Q(num(20),enc(CP)));bad['terms']=copy.deepcopy(terms)
   else:r['output']=I(Q(num(20),enc(C)),Q(num(21),enc(CP)));bad['terms']=copy.deepcopy(terms)
   try:replay(bad)
   except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
   else:raise AssertionError(('malformed proof accepted',mode))
  assert len(terms)<=50000 and len(nodes)<=50000 and time.monotonic()-start<25
  with(OWN/'native-old-side-ps-support20-to21-source-vacuity-certificate.json').open('xb')as f:f.write(raw)
  report.update({'status':'FINITE_NATIVE_SUPPORT_SOURCE_VACUITY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'tree_nodes':sz[name],'tree_depth':dep[name],'negative_controls':negative,'seconds':time.monotonic()-start})
if out is None:report.update({'status':'BOUNDED_STOP_WITHOUT_NATIVE_CERTIFICATE','error':failure,'seconds':time.monotonic()-start})
with(OWN/'native-old-side-ps-support20-to21-source-vacuity-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
