"""Independent symbolic-row native App schema and exact Gamma0 source audit."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus'
CP='6a324cff301d9f8e5b3b0fcfba56d18e441a19b0521fe3ed9bed68c601d7c1ba';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(E/'native-c2-gamma0-shared-app-certificate.json',CP);S=load(K/'x0-full-definition-block-v1.json',SP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',OP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP)
assert len(C['templates'])==105 and C['templates'][:97]==P['templates']and C['terms'][:len(P['terms'])]==P['terms']and C['source_pin']==P['source_pin']
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef)and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)))
v=H/'check-native-actual-c2-witness-support-independent.py';assert hashlib.sha256(v.read_bytes()).hexdigest()=='6ef998fe5a1434b439d65aad2fd700f6275b8634fcb0335caf3cdc30ff9fa586'
exec(compile(ast.Module(body=[n for n in ast.parse(v.read_text()).body if isinstance(n,ast.FunctionDef)and n.name=='substitute_free'],type_ignores=[]),str(v),'exec'))
cm=canon(C['terms']);sm=canon(S['terms']);om=canon(O['terms']);ROW=C['row_parameter'];rv=cm[ROW];assert C['terms'][ROW]==['VAR','gamma0App','row']and C['members']==[30,31]
# Recover actual and old P0 from the enclosing actual two-witness outputs.
j=sm[S['roots']['X0Constant_X17']]
for z in(19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
_,j=conj(exists(j,22));_,j=conj(exists(j,23));_,j=conj(j);np,_=conj(j);assert np==sm[11490]
_,j=allguard(np,24);_,j=allguard(j,25);_,j=imp(j);_,np0=imp(j);ng,_=conj(np0);assert(np0,ng)==(sm[11484],sm[10767])
os=next(s for s in O['templates']if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed');_,j=imp(om[os['output']]);_,j=conj(exists(j,22));payload,_=conj(exists(j,23));_,j=conj(payload);_,j=conj(j);op,_=conj(j);assert op==om[7415]
_,j=allguard(op,17);_,j=allguard(j,20);_,j=imp(j);_,op0=imp(j);og,_=conj(op0);assert(op0,og)==(om[7385],om[6617])
def filterparts(j,labels):
 ar,asu,tr,ts,x,y=labels;_,j=allguard(j,ar);_,j=allguard(j,asu);wellA,j=imp(j);_,j=conj(exists(j,tr));_,j=conj(exists(j,ts));wellT,fil=conj(j);_,j=allguard(fil,x);_,matrix=allguard(j,y)
 lf,rf=conj(matrix);at,meet=imp(lf);assert imp(rf)==(meet,at);arapp,aa=conj(meet)
 return {'WellA':wellA,'WellT':wellT,'Filter':fil,'Matrix':matrix,'AppT':at,'AppR':arapp,'AppA':aa}
oparts=filterparts(og,[12,21,22,23,6,7]);nparts=filterparts(ng,[26,27,28,29,30,31])
for k,oi,ni in [('Filter',6597,10747),('Matrix',6593,10743),('AppT',6569,10080),('AppR',6579,10098),('AppA',6585,10107)]:assert oparts[k]==om[oi]and nparts[k]==sm[ni]
a=substitute_free(substitute_free(oparts['AppT'],6,30),7,31);b=nparts['AppT']
# Symbolically replace only a FREE row occurrence. Record every enclosing
# binder at such an occurrence to determine the exact semantic capture guards.
def row_form(j,old):
 contexts=[]
 @lru_cache(None)
 def go(k,env=()):
  t=ct[k]
  if t[0]=='NUM':assert t[1]==1;return k
  if t[0]=='I':return mk('I',go(t[1],env),go(t[2],env))
  if t[0]=='Q':return mk('Q',t[1],go(t[2],(ct[t[1]][1],)+env))
  assert t[0]=='R';args=[]
  for v in t[1:]:
   assert ct[v][0]=='NUM'
   if ct[v][1]==old and old not in env:contexts.append(env);args.append(rv)
   else:args.append(v)
  return mk('R',*args)
 out=go(j);assert contexts;return out,set(z for e in contexts for z in e),contexts
sa,ca,eca=row_form(a,22);sb,cb,ecb=row_form(b,28);assert ca=={5}and cb=={32}
GENERIC=['gamma0AppRowToCanonical','gamma0CanonicalAppToRow'];allnames=GENERIC+[name+'At'+str(z)for z in(24,26,28)for name in GENERIC]
assert C['roots']==allnames
for sc,left,right in zip(C['templates'][97:99],[sa,sb],[sb,sa]):
 assert sc['parameters']==[ROW]and sc['guards']==[]and cm[sc['output']]==i(left,right)and len(sc['disequalities'])==76
 symbolic=[];fixed=[]
 for x,y in sc['disequalities']:
  if ROW in(x,y):
   v=y if x==ROW else x;assert C['terms'][v][0]=='NUM';symbolic.append(C['terms'][v][1])
  else:assert C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1];fixed.append((x,y))
 assert sorted(symbolic)==[5,32]and len(fixed)==74
 assert all(z['rule']in('CALL','MP','GEN','SYM','H1')for z in sc['proof'])
# All six consumer endpoints match actual source occurrences, not just producer IDs.
for idx,(value,key,oldrow,oi,ni)in enumerate([(24,'AppR',17,6579,10098),(26,'AppA',12,6585,10107),(28,'AppT',22,6569,10080)]):
 olda=oparts[key]
 for x,y in[(oldrow,value),(6,30),(7,31)]:olda=substitute_free(olda,x,y)
 newa=nparts[key];info=C['instances'][str(value)]
 assert info['old_clause_app_term']==oi and info['actual_clause_app_term']==ni and cm[info['old']]==olda and cm[info['actual']]==newa
 assert fv(olda)==fv(newa)=={1,value,30,31}and db(olda)==db(newa)
 for offset,expectedout in enumerate([i(olda,newa),i(newa,olda)]):
  sc=C['templates'][99+2*idx+offset];assert not sc['parameters']and not sc['guards']and len(sc['proof'])==1 and sc['endpoint']==0 and cm[sc['output']]==expectedout
  rr=sc['proof'][0];assert rr['rule']=='CALL'and rr['args'][0]==GENERIC[offset]and len(rr['args'][1])==1 and C['terms'][rr['args'][1][0]]==['NUM',value]and rr['args'][2]==[]
  for x,y in sc['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1]
# Universal symbolic proof replay precedes any diagnostic numeric instance.
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(C);assert len(done)==105 and not counts.get('CODE_ALIAS_R00',0)
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for idx in(97,98):
 for value in(5,32):
  bad=copy.deepcopy(C);sc=bad['templates'][idx];g=next(k for k,p in enumerate(sc['disequalities'])if ROW in p and any(bad['terms'][x]==['NUM',value]for x in p));del sc['disequalities'][g];reject(bad,str(idx)+'_missing_row_guard_'+str(value))
 for mode in('remove_parameter','unknown_SUBST','self_MP','wrong_GEN','reverse_endpoint'):
  bad=copy.deepcopy(C);sc=bad['templates'][idx]
  if mode=='remove_parameter':sc['parameters']=[]
  elif mode=='unknown_SUBST':sc['proof'][0]['rule']='SUBST'
  elif mode=='self_MP':
   j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='wrong_GEN':next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=ROW
  else:sc['output']=C['templates'][195-idx]['output']
  reject(bad,str(idx)+'_'+mode)
# Fresh one-row CALL consumers exercise collisions with unrelated fixed labels.
# These are diagnostics, not the reason for the universal claim.
valid=[]
for value in(0,1,2,8,30,31,100,4096,5,32):
 bad=copy.deepcopy(C);ts=bad['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def inst(j):
  if j==ROW:return term('NUM',value)
  t=ts[j];return j if t[0]in('NUM','VAR')else term(t[0],inst(t[1]),inst(t[2]))
 for g in C['templates'][97:99]:
  output=inst(g['output']);bad['templates'].append({'name':g['name']+'DiagnosticAt'+str(value),'parameters':[],'guards':[],'disequalities':[[inst(x),inst(y)]for x,y in g['disequalities']],'output':output,'proof':[{'rule':'CALL','args':[g['name'],[term('NUM',value)],[]],'formula':output}],'endpoint':0})
 if value in(5,32):reject(bad,'forbidden_instantiation_'+str(value))
 else:d,_,_,_=replay(bad);assert len(d)==107;valid.append(value)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_UNIFORM_GAMMA0_APP_SCHEMA_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'templates':len(done),'literal_parent_templates':97,'parameter':C['terms'][ROW],'symbolic_guards':[5,32],'fixed_true_guards_per_schema':74,'capture_binders':{'old':sorted(ca),'actual':sorted(cb)},'generic_rows':[len(s['proof'])for s in C['templates'][97:99]],'Gamma0_source_fields':{'old':[6617,6597,6593,6569,6579,6585],'actual':[10767,10747,10743,10080,10098,10107]},'exact_consumer_rows':[24,26,28],'diagnostic_allowed_values':valid,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Uniform finite native schema for every natural row distinct from5,32, at fixed member labels30,31 and exact two App layouts. No full Gamma0/P/U or unbounded compiler theorem.'}
assert report['seconds']<25
out=H/'gamma0-shared-app-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
