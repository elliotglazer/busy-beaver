"""Independent exact Gamma4 typed-filter clause conversion review."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus'
CP='e85502ee6631cb6d93b8d66fa309fc9f5aa14d3eb1a489a9dfe1877522da5440';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1024*1024 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(E/'native-actual-c2-p-gamma4-conversion-certificate.json',CP);S=load(K/'x0-full-definition-block-v1.json',SP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',OP)
assert len(C['templates'])==98 and C['templates'][:97]==P['templates'] and C['terms'][:len(P['terms'])]==P['terms'] and C['source_pin']==P['source_pin']
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)));Iff=lambda a,b:And(i(a,b),i(b,a));R=lambda x,y:mk('R',num(x),num(y))
v=H/'check-native-actual-c2-witness-support-independent.py';assert hashlib.sha256(v.read_bytes()).hexdigest()=='6ef998fe5a1434b439d65aad2fd700f6275b8634fcb0335caf3cdc30ff9fa586'
exec(compile(ast.Module(body=[n for n in ast.parse(v.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='substitute_free'],type_ignores=[]),str(v),'exec'))
cm=canon(C['terms']);sm=canon(S['terms']);om=canon(O['terms']);ci={x:j for j,x in enumerate(cm)}
# Recover the actual P and P0 occurrences from their containing witnesses.
j=sm[S['roots']['X0Constant_X17']]
for z in (19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
_,j=conj(exists(j,22));_,j=conj(exists(j,23));_,j=conj(j);np,_=conj(j)
assert np==sm[11490];_,j=allguard(np,24);_,j=allguard(j,25);_,j=imp(j);_,np0=imp(j);assert np0==sm[11484]
_,j=imp(om[O['templates'][-1]['output']]);_,j=conj(exists(j,22));j=exists(j,23);payload,_=conj(j);_,j=conj(payload);_,j=conj(j);op,_=conj(j)
assert op==om[7415];_,j=allguard(op,17);_,j=allguard(j,20);_,j=imp(j);_,op0=imp(j);assert op0==om[7385]
def clauses(j):
 out=[]
 for _ in range(10):a,j=conj(j);out.append(a)
 return out+[j]
ng=clauses(np0)[4];og=clauses(op0)[4];assert ng==sm[11048] and og==om[6798]
oa=substitute_free(og,17,24)
assert fv(og)=={1,17} and fv(oa)==fv(ng)=={1,24} and 24 not in bound(og) and db(oa)==db(ng)
assert {k:cm[v] for k,v in C['definitions'].items()}=={'OldAlignedP0Gamma4':oa,'ActualC2P0Gamma4':ng}
s=C['templates'][-1];NAME='oldAlignedP0Gamma4ToActualC2P0Gamma4'
assert s['name']==NAME and C['roots']==[NAME] and cm[s['output']]==i(oa,ng) and not s['parameters'] and not s['guards']
# Inspect the COMPLETE initial-relation filter existential, not just Nb.
def filter_parts(cl,row,support,x,y,probe):
 drow,inner=conj(exists(cl,row));dsup,rest=conj(exists(inner,support));well,fil=conj(rest)
 dx,body=allguard(fil,x);dy,matrix=allguard(body,y)
 forward,reverse=conj(matrix);appT,meet=imp(forward);meet2,appT2=imp(reverse);assert meet2==meet and appT2==appT
 appS,nb=conj(meet)
 fullNb=And(q(probe,Iff(R(x,probe),R(y,probe))),q(probe,Iff(R(probe,x),R(probe,y))))
 assert nb==fullNb
 assert fv(drow)=={1,row} and fv(dsup)=={1,support} and fv(well)=={1,row,support}
 assert fv(dx)=={1,x} and fv(dy)=={1,y} and fv(appT)=={1,row,x,y} and fv(appS)=={1,24,x,y}
 def app_row(a,expected):
  notq,_=imp(a);tt=ct[notq];assert tt[0]=='Q';p=ct[tt[1]][1];ab,_=imp(tt[2]);_,ab=conj(ab);edge,_=conj(ab);assert edge==R(expected,p)
 app_row(appT,row);app_row(appS,24)
 return {'Drow':drow,'Dsupport':dsup,'Well':well,'Filter':fil,'Dx':dx,'Dy':dy,'Matrix':matrix,'AppT':appT,'AppS':appS,'Nb':nb}
oldparts=filter_parts(oa,22,23,6,7,100);newparts=filter_parts(ng,26,27,28,29,4096)
assert len(s['disequalities'])==177
for a,b in s['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
assert all(z['rule'] in ('CALL','MP','GEN','SYM','H1') for z in s['proof'])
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
for k in (0,1,22,44,66,88,110,132,154,176):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][k];reject(b,'missing_guard_'+str(k))
for mode in ('reverse_endpoint','erase_source_clause','GEN27_to26','reverse_probe_CALL','bad_alpha_actual','open_HYP','invented_ALPHA','self_MP','drop_target_Well','Nb_row_half_only','replace_source_row24_by_filter26'):
 b=copy.deepcopy(C);r=b['templates'][-1];ts=b['terms'];ix={tuple(t):j for j,t in enumerate(ts)};d=b['definitions']
 def term(*a):
  if a not in ix:ix[a]=len(ts);ts.append(list(a))
  return ix[a]
 if mode=='reverse_endpoint':r['output']=term('I',d['ActualC2P0Gamma4'],d['OldAlignedP0Gamma4'])
 elif mode=='erase_source_clause':r['output']=d['ActualC2P0Gamma4']
 elif mode=='GEN27_to26':next(z for z in r['proof'] if z['rule']=='GEN' and ts[z['args'][0]]==['NUM',27])['args'][0]=ix['NUM',26]
 elif mode=='reverse_probe_CALL':next(z for z in r['proof'] if z['rule']=='CALL' and z['args'][0]=='neighborhoodProbe100To4096')['args'][0]='neighborhoodProbe4096To100'
 elif mode=='bad_alpha_actual':next(z for z in r['proof'] if z['rule']=='CALL' and z['args'][0]=='nativeAlphaLiftQuantifiedInputs')['args'][1][0]=ix['NUM',1]
 elif mode in ('open_HYP','invented_ALPHA'):r['proof'][0]['rule']='HYP' if mode=='open_HYP' else 'ALPHA'
 elif mode=='self_MP':
  n,z=next((n,z) for n,z in enumerate(r['proof']) if z['rule']=='MP');z['args'][0]=n
 else:
  if mode=='drop_target_Well':oldidx=ci[And(newparts['Well'],newparts['Filter'])];replacement=ci[newparts['Filter']]
  elif mode=='Nb_row_half_only':oldidx=ci[newparts['Nb']];replacement=ci[conj(newparts['Nb'])[0]]
  else:oldidx=ci[newparts['AppS']];replacement=ci[newparts['AppT']]
  @lru_cache(None)
  def replace(j):
   if j==oldidx:return replacement
   t=ts[j];return j if t[0] in ('NUM','VAR') else term(t[0],replace(t[1]),replace(t[2]))
  target=replace(d['ActualC2P0Gamma4']);assert target!=d['ActualC2P0Gamma4'];r['output']=term('I',d['OldAlignedP0Gamma4'],target);r['proof'][r['endpoint']]['formula']=r['output']
 reject(b,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C2_P_GAMMA4_PASS','certificate_sha256':CP,'source_sha256':SP,'whole_witness_sha256':OP,'parent_sha256':PP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RDP,'templates':len(done),'literal_parent_templates':97,'actual_P_P0_Gamma4':[11490,11484,11048],'old_P_P0_Gamma4':[7415,7385,6798],'old_endpoint_substitution':[17,24],'filter_roles':{'old':[22,23,6,7,100],'actual':[26,27,28,29,4096]},'full_Nb_and_typed_filter_checked':True,'free_labels':[1,24],'rows':len(s['proof']),'guards':len(s['disequalities']),'rules':dict(Counter(z['rule'] for z in s['proof'])),'tree_nodes':sizes[NAME],'tree_depth':depths[NAME],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Complete local Gamma4 forward clause conversion only; no outer P alignment, other Gamma clauses, U or full C2/X0 conclusion.'}
assert report['seconds']<25
out=H/'native-c2-p-gamma4-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
