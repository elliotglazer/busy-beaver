"""Mechanical Q218 rebase: old GATE leaves become calls to a derived schema.
All old template outputs are retained. No full proof or numeral expansion.
"""
from pathlib import Path
from datetime import datetime,timezone
import copy,hashlib,json
H=Path(__file__).resolve().parent;ROOT=H.parents[2]
pp=H/'q218-bundle-adapter-certificate.json';op=ROOT/'lanes/k-schema/viable-alternative/native-r-only-local-library.json'
pr=pp.read_bytes();oldraw=op.read_bytes()
assert hashlib.sha256(pr).hexdigest()=='7d1ffe677a0f02ba42f13e2ec695e936676fcf40b98c2869080904065d36ebb1'
assert hashlib.sha256(oldraw).hexdigest()=='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'
pure=json.loads(pr);old=json.loads(oldraw);terms=[];ix={}
def T(k,*a):
 t=(k,*a)
 if t not in ix:ix[t]=len(terms);terms.append(list(t))
 return ix[t]
def import_cert(c):
 m={}
 for i,t in enumerate(c['terms']):m[i]=T(t[0],*(m[j]for j in t[1:]))if t[0]in('I','Q','R','E')else T(*t)
 out=[]
 for s in c['templates']:
  q=copy.deepcopy(s);q['parameters']=[m[i]for i in s['parameters']];q['output']=m[s['output']]
  for k in ['guards','disequalities']:q[k]=[[m[i]for i in pair]for pair in s.get(k,[])]
  for r in q['proof']:
   r['formula']=m[r['formula']];a=r['args']
   if r['rule']=='CALL':a[1]=[m[i]for i in a[1]]
   elif r['rule']=='GEN':a[0]=m[a[0]]
   elif r['rule']=='R8':a[:4]=[m[i]for i in a[:4]]
   elif r['rule']!='MP':r['args']=[m[i]for i in a]
  out.append(q)
 return out
pt=import_cert(pure);ot=import_cert(old);pd={s['name']:s for s in pt}
for s in ot:
 if s['name']in pd:assert s==pd[s['name']]
def I(a,b):return T('I',a,b)
def Q(x,a):return T('Q',x,a)
def R(a,b):return T('R',a,b)
def E(a,b):return T('E',a,b)
F=T('NUM',1)
def N(a):return I(a,F)
def EX(x,a):return N(Q(x,N(a)))
def AND(a,b):return N(I(a,N(b)))
def cadj(a,b):
 z=E(a,b);u=R(a,b);x=R(z,u);r=I(R(a,u),E(u,b));return EX(z,Q(u,AND(I(r,x),I(x,r))))
a,b,c=[T('VAR','derivedQ218Gate',x)for x in ('a','b','c')]
ev=I(E(a,b),Q(c,E(a,b)));mv=I(R(a,b),Q(c,R(a,b)));theory=cadj(a,b)
oldgate=N(I(ev,I(mv,N(theory))));newgate=N(I(theory,I(ev,N(mv))))
helper={'name':'oldGateFromQ218','parameters':[a,b,c],'guards':[],'disequalities':[[c,a],[c,b]],'output':oldgate,'proof':[
 {'rule':'GATE_Q218','args':[a,b,c],'formula':newgate},
 {'rule':'CALL','args':['q218BundleToQ219',[ev,mv,theory],[]],'formula':I(newgate,oldgate)},
 {'rule':'MP','args':[1,0],'formula':oldgate}],'endpoint':2}
rebased=[];changed=[]
for s in ot:
 if s['name']in pd:continue
 for j,r in enumerate(s['proof']):
  if r['rule']=='GATE':
   r['rule']='CALL';r['args']=['oldGateFromQ218',r['args'],[]];changed.append([s['name'],j])
 rebased.append(s)
cert={'format':'finite-native-library-q218-rebased-v1','terms':terms,'templates':pt+[helper]+rebased,'roots':old['roots'],'source_pin':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd','parent_q219_library_sha256':hashlib.sha256(oldraw).hexdigest(),'pure_adapter_sha256':hashlib.sha256(pr).hexdigest(),'meaning':'Same old theorem outputs; GATE_Q218 is exact TEM guarded bundle; old EMT GATE is derived by pure permutation plus MP.'}
assert not any(r['rule']=='GATE'for s in cert['templates']for r in s['proof'])
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576
p=H/'native-r-only-library-q218.json';assert not p.exists();p.write_bytes(raw)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'MECHANICAL_Q218_REBASE_GENERATED','certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'templates':len(cert['templates']),'terms':len(terms),'old_Gate_leaves_replaced':changed,'original_template_outputs_unchanged':True,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Independent full Q218-native check still required. No old GATE remains as a primitive; only its derived wrapper is used.'}
p=H/'native-r-only-library-q218-generation.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8');print(json.dumps(r,indent=2))