"""Independent audit of P's contravariant C2 Subset conversion."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus'
CP='7469577da4bb669742505b042982ba9d4cba970aac7334b13b2d93c6a0104a23';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1024*1024 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(E/'native-actual-c2-p-subset-conversion-certificate.json',CP);S=load(K/'x0-full-definition-block-v1.json',SP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',OP)
assert len(C['templates'])==98 and C['templates'][:97]==P['templates'] and C['terms'][:len(P['terms'])]==P['terms'] and C['source_pin']==P['source_pin']
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)))
v=H/'check-native-actual-c2-witness-support-independent.py';assert hashlib.sha256(v.read_bytes()).hexdigest()=='6ef998fe5a1434b439d65aad2fd700f6275b8634fcb0335caf3cdc30ff9fa586'
exec(compile(ast.Module(body=[n for n in ast.parse(v.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='substitute_free'],type_ignores=[]),str(v),'exec'))
cm=canon(C['terms']);sm=canon(S['terms']);om=canon(O['terms'])
# New P is the actual C2 output P conjunct after Well.
j=sm[S['roots']['X0Constant_X17']]
for z in (19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
_,j=conj(exists(j,22));_,j=conj(exists(j,23));_,j=conj(j);newp,_=conj(j)
assert newp==sm[11490]
_,j=allguard(newp,24);_,j=allguard(j,25);newwell,j=imp(j);newsub,newp0=imp(j)
assert newsub==sm[10738]
# Old P is carried by the same actual reconstructed Ex22/Ex23 witness.
_,j=imp(om[O['templates'][-1]['output']]);_,j=conj(exists(j,22));j=exists(j,23);payload,_=conj(j);_,j=conj(payload);_,j=conj(j);oldp,_=conj(j)
assert oldp==om[7415]==om[O['definitions']['P_row3']]
_,j=allguard(oldp,17);_,j=allguard(j,20);oldwell,j=imp(j);oldsub,oldp0=imp(j)
assert oldsub==om[7403]
oldaligned=substitute_free(oldsub,17,24)
assert 24 not in bound(oldsub) and fv(oldsub)=={1,17,22} and fv(oldaligned)==fv(newsub)=={1,22,24} and db(oldaligned)==db(newsub)
assert {k:cm[v] for k,v in C['definitions'].items()}=={'ActualC2PSubset':newsub,'OldAlignedPSubset':oldaligned}
assert C['actual_c2_source_term']==10738 and C['actual_c2_p_source_term']==11490 and C['old_subset_source_term']==7403
s=C['templates'][-1];NAME='actualC2PSubsetToOldAlignedSubset'
assert s['name']==NAME and C['roots']==[NAME] and cm[s['output']]==i(newsub,oldaligned) and not s['parameters'] and not s['guards']
# Check actual binary inclusion and source member guards, not only alpha shape.
_,mat=allguard(newsub,26);_,mat=allguard(mat,27);left,right=imp(mat)
assert fv(left)=={1,24,26,27} and fv(right)=={1,22,26,27}
_,matold=allguard(oldaligned,6);_,matold=allguard(matold,7);leftold,rightold=imp(matold)
assert fv(leftold)=={1,24,6,7} and fv(rightold)=={1,22,6,7}
assert len(s['disequalities'])==130
for a,b in s['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
assert all(z['rule'] in ('CALL','MP','GEN','H1','SYM') for z in s['proof'])
rp=H/'check-native-library-q218.py';RDP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RDP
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
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for k in (0,1,13,26,39,52,65,78,91,104,117,129):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][k];reject(b,'missing_guard_'+str(k))
for mode in ('wrong_variance','erase_subset_premise','wrong_GEN27_to26','reverse_probe_CALL','bad_alpha_actual','open_HYP','invented_SUBST','self_MP','old_row17_not_aligned','reverse_binary_inclusion'):
 b=copy.deepcopy(C);r=b['templates'][-1];ts=b['terms'];ix={tuple(t):j for j,t in enumerate(ts)};d=b['definitions']
 def term(*a):
  if a not in ix:ix[a]=len(ts);ts.append(list(a))
  return ix[a]
 if mode=='wrong_variance':r['output']=term('I',d['OldAlignedPSubset'],d['ActualC2PSubset'])
 elif mode=='erase_subset_premise':r['output']=d['OldAlignedPSubset']
 elif mode=='wrong_GEN27_to26':next(z for z in r['proof'] if z['rule']=='GEN' and ts[z['args'][0]]==['NUM',27])['args'][0]=ix['NUM',26]
 elif mode=='reverse_probe_CALL':next(z for z in r['proof'] if z['rule']=='CALL' and z['args'][0]=='neighborhoodProbe4096To100')['args'][0]='neighborhoodProbe100To4096'
 elif mode=='bad_alpha_actual':next(z for z in r['proof'] if z['rule']=='CALL' and z['args'][0]=='nativeAlphaLiftQuantifiedInputs')['args'][1][0]=ix['NUM',1]
 elif mode in ('open_HYP','invented_SUBST'):r['proof'][0]['rule']='HYP' if mode=='open_HYP' else 'SUBST'
 elif mode=='self_MP':
  n,z=next((n,z) for n,z in enumerate(r['proof']) if z['rule']=='MP');z['args'][0]=n
 elif mode=='old_row17_not_aligned':
  @lru_cache(None)
  def importold(j):
   t=O['terms'][j];return term(*t) if t[0] in ('NUM','VAR') else term(t[0],importold(t[1]),importold(t[2]))
  r['output']=term('I',d['ActualC2PSubset'],importold(7403));r['proof'][r['endpoint']]['formula']=r['output']
 else:
  # Reverse only the innermost inclusion; keep both actual D guards/binders.
  out=d['OldAlignedPSubset'];q6=ts[out];i6=ts[q6[2]];q7=ts[i6[2]];i7=ts[q7[2]];edge=ts[i7[2]];assert edge[0]=='I'
  newedge=term('I',edge[2],edge[1]);new7=term('Q',q7[1],term('I',i7[1],newedge));new6=term('Q',q6[1],term('I',i6[1],new7));r['output']=term('I',d['ActualC2PSubset'],new6);r['proof'][r['endpoint']]['formula']=r['output']
 reject(b,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C2_P_SUBSET_PASS','certificate_sha256':CP,'source_sha256':SP,'whole_witness_sha256':OP,'parent_sha256':PP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RDP,'templates':len(done),'literal_parent_templates':97,'actual_P_and_Subset':[11490,10738],'old_P_and_Subset':[7415,7403],'outer_relation_labels':{'actual':[24,25],'old':[17,20]},'old_endpoint_lexical_substitution':[17,24],'direction':'actual subset implies aligned old subset','free_labels':[1,22,24],'rows':len(s['proof']),'guards':len(s['disequalities']),'rules':dict(Counter(z['rule'] for z in s['proof'])),'tree_nodes':sizes[NAME],'tree_depth':depths[NAME],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'One contravariant Subset guard only; no outer P alignment, P0/Gamma11, U, whole C2 or kernel conclusion.'}
assert report['seconds']<25
out=H/'native-actual-c2-p-subset-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
