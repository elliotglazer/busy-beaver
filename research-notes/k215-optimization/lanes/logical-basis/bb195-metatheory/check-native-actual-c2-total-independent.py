"""Independent bounded review of C2's exact forward Total conversion."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus'
CP='7d6e3ad7969b887213dcbbad26d792fdf820af6a224ceb5460a3ed7ac602a81a';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='32968b6cfcc4972141ecd02636ae3c2d004b4a02dab300dca65abe5e38be700a'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1024*1024 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(E/'native-actual-c2-total-conversion-certificate.json',CP);S=load(K/'x0-full-definition-block-v1.json',SP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);O=load(W/'review/q218-u-integration/native-empty-source-typed-u-constant-map-certificate.json',OP)
assert len(C['templates'])==98 and C['templates'][:97]==P['templates'] and C['terms'][:len(P['terms'])]==P['terms'] and C['source_pin']==P['source_pin'] and C['parent_certificate_sha256']==PP
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)))
v=H/'check-native-actual-c2-witness-support-independent.py';assert hashlib.sha256(v.read_bytes()).hexdigest()=='6ef998fe5a1434b439d65aad2fd700f6275b8634fcb0335caf3cdc30ff9fa586'
exec(compile(ast.Module(body=[n for n in ast.parse(v.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='substitute_free'],type_ignores=[]),str(v),'exec'))
cm=canon(C['terms']);sm=canon(S['terms']);om=canon(O['terms'])
# Recover the old Fun from the actual same-witness existential conclusion.
oldprem,oldex=imp(om[O['templates'][-1]['output']]);row=exists(oldex,3);_,ex14=conj(row);sup=exists(ex14,14);oldbody,extra=conj(sup);oldfun,oldedges=conj(extra)
assert oldfun==om[O['definitions']['Fun_h3_X11_Y12']]
special=oldfun
for a,b in ((3,22),(11,17),(12,20)):special=substitute_free(special,a,b)
oldrange,oldtotal=conj(special)
# Recover the actual Fun and Total from the C2 clause, not metadata alone.
j=sm[S['roots']['X0Constant_X17']]
for z in (19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
_,j=conj(exists(j,22));_,j=conj(exists(j,23))
for _ in range(3):_,j=conj(j)
newfun,newedges=conj(j);newrange,newtotal=conj(newfun)
assert newfun==sm[13385] and newtotal==sm[13382]
assert C['actual_c2_source_term']==13382 and C['actual_c2_fun_source_term']==13385
assert {k:cm[v] for k,v in C['definitions'].items()}=={'OldFixedTotal22X17Y20':oldtotal,'ActualC2Total':newtotal}
s=C['templates'][-1];NAME='oldTotal22X17Y20ToActualC2Total'
assert s['name']==NAME and C['roots']==[NAME] and cm[s['output']]==i(oldtotal,newtotal) and not s['parameters'] and not s['guards']
assert fv(oldtotal)==fv(newtotal)=={1,17,22} and 20 not in fv(newtotal)
assert fv(special)==fv(newfun)=={1,17,20,22} and db(oldtotal)==db(newtotal)
# Exact totality structure. Unique uses the candidate input x and compares
# its alternate output with the chosen output; no target-class premise occurs.
_,newbody=allguard(newtotal,24);xdiag,exout=imp(newbody);d25,outbody=conj(exists(exout,25));edge,unique=conj(outbody);d26,unique_body=allguard(unique,26);otheredge,nb=imp(unique_body)
assert fv(xdiag)=={1,17,24} and fv(edge)=={1,22,24,25} and fv(otheredge)=={1,22,24,26} and fv(nb)=={25,26}
assert len(s['disequalities'])==153
for a,b in s['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
assert all(r['rule'] in ('CALL','MP','GEN','SYM','H1') for r in s['proof'])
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
for k in (0,1,15,30,45,60,75,90,105,120,135,152):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][k];reject(b,'missing_guard_'+str(k))
for mode in ('drop_old_Total','reverse_endpoint','use_Range_as_Total','GEN25_to24','bad_alpha_actual','reverse_probe_CALL','open_HYP','invented_ALPHA','self_MP','self_CALL'):
 b=copy.deepcopy(C);r=b['templates'][-1];ts=b['terms'];ix={tuple(t):j for j,t in enumerate(ts)};d=b['definitions']
 def term(*a):
  if a not in ix:ix[a]=len(ts);ts.append(list(a))
  return ix[a]
 if mode=='drop_old_Total':r['output']=d['ActualC2Total']
 elif mode=='reverse_endpoint':r['output']=term('I',d['ActualC2Total'],d['OldFixedTotal22X17Y20'])
 elif mode=='use_Range_as_Total':
  # Import the exact actual Range DAG into this certificate without expansion.
  @lru_cache(None)
  def imp_source(k):
   t=S['terms'][k];return term(*t) if t[0]=='NUM' else term(t[0],imp_source(t[1]),imp_source(t[2]))
  # Numeric source Fun has canonical And form, so its left component is Range.
  sr=S['terms'][S['terms'][13385][1]][1]
  rg=imp_source(sr);assert rg!=d['ActualC2Total'];r['output']=term('I',d['OldFixedTotal22X17Y20'],rg);r['proof'][r['endpoint']]['formula']=r['output']
 elif mode=='GEN25_to24':next(z for z in r['proof'] if z['rule']=='GEN' and ts[z['args'][0]]==['NUM',25])['args'][0]=ix['NUM',24]
 elif mode=='bad_alpha_actual':next(z for z in r['proof'] if z['rule']=='CALL' and z['args'][0]=='nativeAlphaLiftQuantifiedInputs')['args'][1][0]=ix['NUM',1]
 elif mode=='reverse_probe_CALL':next(z for z in r['proof'] if z['rule']=='CALL' and z['args'][0]=='neighborhoodProbe100To4096')['args'][0]='neighborhoodProbe4096To100'
 elif mode=='open_HYP':r['proof'][0]['rule']='HYP'
 elif mode=='invented_ALPHA':r['proof'][0]['rule']='ALPHA'
 elif mode=='self_CALL':next(z for z in r['proof'] if z['rule']=='CALL')['args'][0]=NAME
 else:
  n,z=next((n,z) for n,z in enumerate(r['proof']) if z['rule']=='MP');z['args'][0]=n
 reject(b,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_ACTUAL_C2_TOTAL_PASS','certificate_sha256':CP,'source_sha256':SP,'old_actual_witness_sha256':OP,'parent_sha256':PP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'templates':len(done),'literal_parent_templates':97,'actual_source_fun':13385,'actual_source_total':13382,'same_old_existential_body_checked':True,'free_coordinate_substitutions':[[3,22],[11,17],[12,20]],'debruijn_identity':True,'free_Total_labels':[1,17,22],'target_total_binders':[24,25,26],'rows':len(s['proof']),'guards':len(s['disequalities']),'rules':dict(Counter(z['rule'] for z in s['proof'])),'tree_nodes':sizes[NAME],'tree_depth':depths[NAME],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact forward Total conversion only. Syntax substitution into old Fun is not a proof of whole-witness specialization. No P/U, full Fun/C2/X0 or numeric bound claim.'}
assert report['seconds']<25
out=H/'native-actual-c2-total-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
