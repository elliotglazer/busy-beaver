"""Independent row31-NoApp source reconstruction and bounded compact replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import copy, hashlib, json, time
W=Path(__file__).resolve().parents[3]
H=W/'lanes/k-schema/viable-alternative'
started=time.monotonic()
checker=H/'check_native_row31_noapp_hygienic.py'
assert hashlib.sha256(checker.read_bytes()).hexdigest()=='98a15721a358c624ddb1d924fdc3c787ec5058bc05666a6970b44514437e9c0b'
env={'__file__':str(checker)}
exec(compile(checker.read_text().split('result=check(C);negative=[]')[0],str(checker),'exec'),env)
c=env['C'];ts=c['terms'];pool={tuple(t):i for i,t in enumerate(ts)}
assert (H/'native-row31-noapp-hygienic-certificate.json').stat().st_size<2*1048576
num=lambda n:pool['NUM',n]
op=lambda k,a,b:pool[k,a,b]
I=lambda a,b:op('I',a,b)
Q=lambda n,a:op('Q',num(n),a)
R=lambda a,b:op('R',num(a),num(b))
N=lambda a:I(a,num(1))
And=lambda a,b:N(I(a,N(b)))
Or=lambda a,b:I(N(a),b)
Iff=lambda a,b:And(I(a,b),I(b,a))
Ex=lambda n,a:N(Q(n,N(a)))
def Nb(probe,x,y):
 return And(Q(probe,Iff(R(x,probe),R(y,probe))),Q(probe,Iff(R(probe,x),R(probe,y))))
# Rebuild the source macros directly. No roots from either source are used here.
def old_noapp():
 D=lambda x:Q(2,I(R(1,2),R(x,2)))
 AD=lambda x,a:Q(x,I(D(x),a))
 ED=lambda x,a:Ex(x,And(D(x),a))
 sg=lambda x,z:AD(10,Iff(R(z,10),Nb(100,10,x)))
 db=lambda x,y,z:AD(10,Iff(R(z,10),Or(Nb(100,10,x),Nb(100,10,y))))
 pair=ED(8,ED(9,And(sg(6,8),And(db(6,7,9),db(8,9,5)))))
 return AD(6,AD(7,N(ED(5,And(R(31,5),pair)))))
def new_noapp():
 D=lambda x,d:Q(17+d,I(R(1,17+d),R(x,17+d)))
 def ED(d,body):
  x=17+d
  return Ex(x,And(D(x,d+1),body(x,d+1)))
 def AD(d,body):
  x=17+d
  return Q(x,I(D(x,d+1),body(x,d+1)))
 sg=lambda x,z,d:AD(d,lambda k,e:Iff(R(z,k),Nb(4096,k,x)))
 db=lambda x,y,z,d:AD(d,lambda k,e:Iff(R(z,k),Or(Nb(4096,k,x),Nb(4096,k,y))))
 pair=lambda x,y,p,d:ED(d,lambda s,e:ED(e,lambda t,f:And(sg(x,s,f),And(db(x,y,t,f),db(s,t,p,f)))))
 return AD(0,lambda u,d:AD(d,lambda v,e:N(ED(e,lambda p,f:And(R(31,p),pair(u,v,p,f))))))
a,b=old_noapp(),new_noapp()
assert c['definitions']=={'old_NoApp':a,'new_NoApp':b}
assert [s['output'] for s in c['templates'][-2:]]==[I(a,b),I(b,a)]
assert c['roots']==['row31FixedNoAppToHygienicNoApp','row31HygienicNoAppToFixedNoApp']
@lru_cache(None)
def canon(j,stack=()):
 t=ts[j]
 if t[0]=='NUM':assert t==['NUM',1];return ('F',)
 if t[0]=='I':return ('I',canon(t[1],stack),canon(t[2],stack))
 if t[0]=='Q':return ('Q',canon(t[2],(ts[t[1]][1],)+stack))
 assert t[0]=='R'
 def label(k):
  v=ts[k][1]
  return ('bound',stack.index(v)) if v in stack else ('free',v)
 return ('R',label(t[1]),label(t[2]))
assert canon(a)==canon(b),'Binding incidence or free labels changed'
def bound_labels(root):
 seen=set();labels=set();todo=[root]
 while todo:
  j=todo.pop()
  if j in seen:continue
  seen.add(j);t=ts[j]
  if t[0]=='I':todo.extend(t[1:])
  elif t[0]=='Q':labels.add(ts[t[1]][1]);todo.append(t[2])
  else:assert t[0] in ('NUM','R')
 return labels
assert bound_labels(a)=={2,5,6,7,8,9,10,100}
assert bound_labels(b)=={17,18,19,20,21,22,23,4096}
parent_names={s['name'] for s in c['templates'][:97]}
assert all(r['args'][0] in parent_names for s in c['templates'][-2:] for r in s['proof'] if r['rule']=='CALL')
result=env['check'](c)
assert all(s['parameters']==[] and s['guards']==[] for s in c['templates'][-2:])
negatives=[]
for mode in ('changed_old_definition','changed_new_definition','free_label_GEN','future_MP','wrong_probe_actual','open_HYP','wrong_endpoint','wrong_free_row','capture_row'):
 d=copy.deepcopy(c);s=d['templates'][-2]
 if mode=='changed_old_definition':d['definitions']['old_NoApp']=b
 elif mode=='changed_new_definition':d['definitions']['new_NoApp']=a
 elif mode=='free_label_GEN':
  r=next(r for r in s['proof'] if r['rule']=='GEN');r['args'][0]=num(31) if r['args'][0]!=num(31) else num(6)
 elif mode=='future_MP':
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='MP');r['args'][0]=j
 elif mode=='wrong_probe_actual':
  r=next(r for r in s['proof'] if r['rule']=='CALL' and r['args'][0]=='neighborhoodProbe100To4096');r['args'][1][0]=num(100)
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode in ('wrong_free_row','capture_row'):d['terms'][num(31)]=['NUM',32 if mode=='wrong_free_row' else 17]
 else:s['output']=I(b,a)
 try:env['check'](d)
 except (AssertionError,KeyError,IndexError,ValueError):negatives.append(mode)
 else:raise AssertionError(('accepted mutation',mode))
# Native guard-consumption tests bypass the separate declared-count assertion.
for index in (0,1,15,30,45,60,75,90,100,102):
 d=copy.deepcopy(c);del d['templates'][-2]['disequalities'][index]
 try:env['replay'](d)
 except (AssertionError,KeyError,IndexError,ValueError):negatives.append('missing_guard_'+str(index))
 else:raise AssertionError(('unused tested guard',index))
assert time.monotonic()-started<25
report={'status':'INDEPENDENT_ROW31_NOAPP_SOURCE_AND_NATIVE_PASS','certificate_sha256':env['CP'],
 'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'source_reconstructed_old':a,'source_reconstructed_new':b,'binding_incidence_equal':True,'source_rebuild_uses_row31_only_in_application_R_operand':True,
 'free_labels':[1,31],'literal_guard_count_each':103,'templates_replayed':99,
 'roots':result['roots'],'negative_controls':negatives,'seconds':time.monotonic()-started,
 'scope':'Exact closed old/hygienic NoApp(row31) implications only; no arbitrary parameter substitution, whole X0, kernel, or literal run claim.'}
print(json.dumps(report,indent=2))
