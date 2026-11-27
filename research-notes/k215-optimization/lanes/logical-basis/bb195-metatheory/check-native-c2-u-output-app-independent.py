"""Independent bounded source-occurrence and native U-output-App review."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/q-machine/viable-alternative'
CP='ed7f0a1552ffc268450464390b051bd770177cedac96fece355146222cb81adc';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1024*1024 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(M/'native-actual-c2-u-output-app-certificate.json',CP);S=load(K/'x0-full-definition-block-v1.json',SP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',OP)
assert len(C['templates'])==99 and C['templates'][:97]==P['templates'] and C['terms'][:len(P['terms'])]==P['terms'] and C['source_pin']==P['source_pin']
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)));Iff=lambda a,b:And(i(a,b),i(b,a));R=lambda x,y:mk('R',num(x),num(y))
v=H/'check-native-actual-c2-witness-support-independent.py';assert hashlib.sha256(v.read_bytes()).hexdigest()=='6ef998fe5a1434b439d65aad2fd700f6275b8634fcb0335caf3cdc30ff9fa586'
exec(compile(ast.Module(body=[n for n in ast.parse(v.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='substitute_free'],type_ignores=[]),str(v),'exec'))
cm=canon(C['terms']);sm=canon(S['terms']);om=canon(O['terms']);ci={x:j for j,x in enumerate(cm)}
def path(j,s):
 for z in s:j=conj(j)[z=='R']
 return j
# Find U inside the actual source and actual rebuilt witness, not a free label.
j=sm[S['roots']['X0Constant_X17']]
for z in (19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
_,j=conj(exists(j,22));actual_body=exists(j,23);nu=path(actual_body,'RRRL');assert nu==sm[13199]
root=next(x for x in O['templates'] if x['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
_,j=imp(om[root['output']]);_,j=conj(exists(j,22));old_body=exists(j,23);ou=path(old_body,'LRRRL');assert ou==om[18676]
assert fv(ou)==fv(nu)=={1,22}
def extract(j,labels):
 r,s,t,v,x,y=labels;ds=[];d,j=allguard(j,r);ds.append(d);d,j=allguard(j,s);ds.append(d);ws,j=imp(j);ps,exroot=imp(j)
 d,j=conj(exists(exroot,t));ds.append(d);d,j=conj(exists(j,v));ds.append(d);wt,j=conj(j);pt,union=conj(j)
 d,j=allguard(union,x);ds.append(d);d,matrix=allguard(j,y);ds.append(d);lr,rl=conj(matrix);at,disj=imp(lr);assert imp(rl)==(disj,at)
 nr,ass=imp(disj);ar,f=imp(nr);assert f==F
 assert fv(ws)=={1,r,s} and fv(ps)=={1,r} and fv(wt)=={1,t,v} and fv(pt)=={1,t}
 for d,z in zip(ds,labels):assert fv(d)=={1,z}
 assert fv(at)=={1,t,x,y} and fv(ar)=={1,22,x,y} and fv(ass)=={1,r,x,y}
 return {'WellS':ws,'PS':ps,'Existential':exroot,'WellT':wt,'PT':pt,'Union':union,'Matrix':matrix,'AppT':at,'AppR':ar,'AppS':ass,'domains':ds}
op=extract(ou,[40,41,42,43,6,7]);np=extract(nu,[24,25,26,27,28,29])
for key,oi,si in [('WellS',7642,9788),('PS',7436,12236),('Existential',13085,13193),('WellT',12599,9850),('PT',7457,13164),('Union',12608,13175),('Matrix',12604,13171),('AppT',7446,9893),('AppR',6569,9902),('AppS',7425,9911)]:assert op[key]==om[oi] and np[key]==sm[si]
assert op['domains']==[om[x]for x in [7627,7630,12592,7654,6392,6395]] and np['domains']==[sm[x]for x in [34,375,380,589,594,723]]
a=op['AppT']
for x,y in [(42,26),(6,28),(7,29)]:a=substitute_free(a,x,y)
b=np['AppT'];assert fv(a)==fv(b)=={1,26,28,29} and db(a)==db(b)
assert {k:cm[v]for k,v in C['definitions'].items()}=={'fixed_App26_28_29':a,'actual_C2_U_App26_28_29':b}
expected=['fixedUOutputAppToActualC2UOutputApp','actualC2UOutputAppToFixedUOutputApp'];assert C['roots']==expected
for sc,left,right in zip(C['templates'][-2:],[a,b],[b,a]):
 assert sc['name'] in expected and not sc['parameters'] and not sc['guards'] and cm[sc['output']]==i(left,right) and len(sc['disequalities'])==76
 for x,y in sc['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM' and C['terms'][x][1]!=C['terms'][y][1]
 assert all(z['rule']in('CALL','MP','GEN','SYM','H1')for z in sc['proof'])
rp=H/'check-native-library-q218.py';RDP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RDP
body=[]
for n in ast.parse(rp.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(C);assert len(done)==99 and not counts.get('CODE_ALIAS_R00',0)
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for offset in (-2,-1):
 for k in (0,15,30,45,60,75):
  bad=copy.deepcopy(C);del bad['templates'][offset]['disequalities'][k];reject(bad,str(offset)+'_missing_guard_'+str(k))
 for mode in ('reverse_endpoint','wrong_GEN','reverse_probe','invented_ALPHA','self_MP','wrong_output_row'):
  bad=copy.deepcopy(C);sc=bad['templates'][offset];ts=bad['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
  def term(*z):
   if z not in ix:ix[z]=len(ts);ts.append(list(z))
   return ix[z]
  if mode=='reverse_endpoint':sc['output']=C['templates'][-1 if offset==-2 else -2]['output']
  elif mode=='wrong_GEN':next(z for z in sc['proof']if z['rule']=='GEN')['args'][0]=ix['NUM',26]
  elif mode=='reverse_probe':
   rr=next(z for z in sc['proof']if z['rule']=='CALL'and z['args'][0]in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'));rr['args'][0]='neighborhoodProbe4096To100'if rr['args'][0]=='neighborhoodProbe100To4096'else'neighborhoodProbe100To4096'
  elif mode=='invented_ALPHA':sc['proof'][0]['rule']='ALPHA'
  elif mode=='self_MP':
   j,rr=next((j,z)for j,z in enumerate(sc['proof'])if z['rule']=='MP');rr['args'][0]=j
  else:
   outa=substitute_free(b,26,22);tmp=[]
   def add(k):
    t=ct[k]
    return term(*t)if t[0]in('NUM','VAR')else term(t[0],add(t[1]),add(t[2]))
   # DAG memoization prevents expanded expression construction.
   add=lru_cache(None)(add);out=add(outa);sc['output']=term('I',bad['definitions']['fixed_App26_28_29'],out)if offset==-2 else term('I',out,bad['definitions']['fixed_App26_28_29']);sc['proof'][sc['endpoint']]['formula']=sc['output']
  reject(bad,str(offset)+'_'+mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C2_U_OUTPUT_APP_PASS','certificate_sha256':CP,'source_sha256':SP,'old_witness_sha256':OP,'parent_sha256':PP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RDP,'templates':len(done),'exact_parent_templates':97,'actual_U_App':[13199,9893],'old_U_App':[18676,7446],'formula_only_free_roles':[[42,26],[6,28],[7,29]],'free_labels':[1,26,28,29],'root_rows':{s['name']:len(s['proof'])for s in C['templates'][-2:]},'root_guards':76,'rules':dict(counts),'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Both local App conversions; no surrounding U alpha, P guards, full U/C2/X0 or uniform compiler theorem.'}
assert report['seconds']<25
out=H/'native-c2-u-output-app-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
