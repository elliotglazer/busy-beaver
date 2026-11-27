"""Independent compact Q218 adapter/rebase/source-map review."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
META=ROOT/'lanes/logical-basis/bb195-metatheory';THEORY=ROOT/'lanes/k-schema/viable-alternative'
PINS={'q218-bundle-adapter-certificate.json':'7d1ffe677a0f02ba42f13e2ec695e936676fcf40b98c2869080904065d36ebb1',
'native-r-only-library-q218.json':'3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36',
'q218-source-kind-map.json':'b066b5542b29cda6f0e2d904d9f50ca0b8c11adc6d4178b8eced6c11a6f84cce',
'q218-native-library-transfer.txt':'b245ffea062d7f22b3cf2acf02a6f6b7c88f3fceca72f4ea1ad81e6850242cfd',
'q218-source-kind-map-proof.txt':'57b54ec1c954958c1e17b620dfed60fe02a92e56b8f14ac5e54a88479b8b983b'}
for f,h in PINS.items():assert hashlib.sha256((META/f).read_bytes()).hexdigest()==h
A=json.loads((META/'q218-bundle-adapter-certificate.json').read_text());C=json.loads((META/'native-r-only-library-q218.json').read_text());K=json.loads((META/'q218-source-kind-map.json').read_text())
p=THEORY/'native-r-only-local-library.json';assert hashlib.sha256(p.read_bytes()).hexdigest()=='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0';B=json.loads(p.read_text())
reader=HERE/'review_native_implication_transport.py';mod=ast.parse(reader.read_text())
fs=[n for n in mod.body if isinstance(n,ast.FunctionDef)and n.name!='check']
core=copy.deepcopy(next(n for n in mod.body if isinstance(n,ast.FunctionDef)and n.name=='check'))
end=next(i for i,n in enumerate(core.body)if isinstance(n,ast.Assert)and "cert['roots']"in ast.unparse(n.test))
core.name='replay';core.body=core.body[1:end]+[ast.parse('return proved,sizes,maxdepth,counts').body[0]]
class NewGate(ast.NodeTransformer):
 def visit_Constant(self,n):return ast.copy_location(ast.Constant('GATE_Q218'),n)if n.value=='GATE'else n
core=NewGate().visit(core)
ns={'lru_cache':lru_cache,'Counter':Counter}
exec(compile(ast.fix_missing_locations(ast.Module(body=fs+[core],type_ignores=[])),str(reader),'exec'),ns)
oldgate=ns['expected_gate']
def newgate(a,b,c):
 z=['E',a,b];u=['R',a,b]
 n=lambda x:['I',x,'F'];conj=lambda x,y:n(['I',x,n(y)])
 X=['R',z,u];Y=['I',['R',a,u],['E',u,b]]
 T=n(['Q',z,n(['Q',u,conj(['I',Y,X],['I',X,Y])])])
 E=['I',['E',a,b],['Q',c,['E',a,b]]]
 M=['I',['R',a,b],['Q',c,['R',a,b]]]
 return n(['I',T,['I',E,n(M)]])
ns['expected_gate']=newgate
source218=ROOT/'lanes/q-machine/viable-alternative/q219-bundle-TEM.sites.json'
source219=ROOT/'lanes/q-machine/viable-alternative/q-full219/source.sites.json'
assert hashlib.sha256(source218.read_bytes()).hexdigest()=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
assert hashlib.sha256(source219.read_bytes()).hexdigest()=='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
audit=json.loads((THEORY/'q218-logical-delta-audit.json').read_text())
assert audit['sources']['218']['forms'][1]==newgate('a','b','c')
assert audit['sources']['219']['forms'][1]==oldgate('a','b','c')

def adapter(a):
 assert len(a['templates'])==59
 assert all(r['rule']in('R8','MP','CALL')for s in a['templates']for r in s['proof'])
 assert all(t[0]in('I','VAR','NUM')for t in a['terms'])
 assert all(t==['NUM',1]for t in a['terms']if t[0]=='NUM')
 done,sizes,depths,counts=ns['replay'](a);ix={tuple(t):i for i,t in enumerate(a['terms'])}
 I=lambda x,y:ix[('I',x,y)];F=ix[('NUM',1)]
 assert a['roots']==['q219BundleToQ218','q218BundleToQ219']
 for name in a['roots']:
  s=done[name];assert len(s['parameters'])==3 and s['guards']==s.get('disequalities',[])==[]
  e,m,t=s['parameters'];old=I(I(e,I(m,I(t,F))),F);new=I(I(t,I(e,I(m,F))),F)
  assert s['output']==(I(old,new)if name=='q219BundleToQ218'else I(new,old))
  assert len(s['proof'])==127 and sizes[name]==1176855
 return done,sizes

def rebase(c):
 assert c['source_pin']==PINSOURCE218
 assert c['parent_q219_library_sha256']==K['old_library_sha256'] and c['pure_adapter_sha256']==PINS['q218-bundle-adapter-certificate.json']
 assert len(c['templates'])==95 and c['roots']==B['roots']
 assert c['terms'][:len(A['terms'])]==A['terms'] and c['templates'][:59]==A['templates']
 done,sizes,depths,counts=ns['replay'](c)
 ix={tuple(t):i for i,t in enumerate(c['terms'])}
 @lru_cache(None)
 def mp(t):
  v=B['terms'][t]
  return ix[tuple(v)]if v[0]in('VAR','NUM')else ix[(v[0],mp(v[1]),mp(v[2]))]
 changed=0
 for s in B['templates']:
  q=done[s['name']]
  assert q['parameters']==[mp(t)for t in s['parameters']]
  assert q['output']==mp(s['output'])and q['endpoint']==s['endpoint']
  for field in('guards','disequalities'):assert q.get(field,[])==[[mp(t)for t in pair]for pair in s.get(field,[])]
  assert len(q['proof'])==len(s['proof'])
  for r,v in zip(s['proof'],q['proof']):
   assert v['formula']==mp(r['formula']);op=r['rule'];args=r['args']
   if op=='GATE':expected=['oldGateFromQ218',[mp(t)for t in args],[]];kind='CALL';changed+=1
   elif op=='CALL':expected=[args[0],[mp(t)for t in args[1]],args[2]];kind=op
   elif op=='MP':expected=args;kind=op
   elif op=='GEN':expected=[mp(args[0]),args[1]];kind=op
   elif op=='R8':expected=[*[mp(t)for t in args[:4]],args[4]];kind=op
   else:expected=[mp(t)for t in args];kind=op
   assert v['rule']==kind and v['args']==expected
 assert changed==14 and counts['GATE_Q218']==1 and not counts['GATE']
 w=done['oldGateFromQ218'];assert len(w['proof'])==3 and w['guards']==[]
 a,b,z=w['parameters'];assert w['disequalities']==[[z,a],[z,b]]
 assert w['proof'][0]['rule']=='GATE_Q218'and w['proof'][1]['args'][0]=='q218BundleToQ219'and w['proof'][2]['args']==[1,0]
 assert sizes['oldGateFromQ218']==1176857 and max(sizes.values())==6303316
 return done,sizes,counts
PINSOURCE218='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
adapter(A);done,sizes,counts=rebase(C)
# Compute numerical constructor-depth profiles independently, without trees.
def depth_profile(cert):
 ts=cert['terms'];p=[]
 def merge(*ps):
  z={}
  for v in ps:
   for k,d in v.items():z[k]=max(z.get(k,-1),d)
  return z
 for i,t in enumerate(ts):
  if t[0]=='VAR':z={i:0}
  elif t[0]=='NUM':z={-1:0}
  else:z={k:d+1 for k,d in merge(p[t[1]],p[t[2]]).items()}
  p.append(z)
 finished={};mx=0
 for s in cert['templates']:
  prof=merge(p[s['output']],*(p[t]for f in('guards','disequalities')for pair in s.get(f,[])for t in pair))
  for r in s['proof']:
   op=r['rule'];ar=r['args'];rp=p[r['formula']]
   if op=='CALL':
    old,oldprof=finished[ar[0]];actual=dict(zip(old['parameters'],ar[1]));composed={}
    for k,d in oldprof.items():
     ap={-1:0}if k==-1 else p[actual[k]]
     composed=merge(composed,{j:d+e for j,e in ap.items()})
    rp=merge(rp,composed,*(p[t]for t in ar[1]))
   elif op=='GEN':rp=merge(rp,p[ar[0]])
   elif op!='MP':rp=merge(rp,*(p[t]for t in(ar[:4]if op=='R8'else ar)))
   prof=merge(prof,rp)
  finished[s['name']]=(s,prof);mx=max(mx,*prof.values())
 return mx
assert depth_profile(A)==39 and depth_profile(C)==52
# Exact source-kind map, including old AX/head8 -> derived CALL59.
assert K['old_Gate_wrapper_new_id']==59 and C['templates'][59]['name']=='oldGateFromQ218'
assert len(K['map'])==92
for i,row in enumerate(K['map']):
 assert row['old_id']==i and row['name']==B['templates'][i]['name']
 assert C['templates'][row['new_id']]['name']==row['name']and row['arity']==len(B['templates'][i]['parameters'])
assert max(r['new_id']for r in K['map'])==94<128
negative=[]
for mode in('pure_GATE','pure_wrong_falsum','pure_wrong_direction','old_GATE','missing_guard','circular_wrapper','wrong_H3','changed_interface','wrong_kind_map'):
 a=copy.deepcopy(A);c=copy.deepcopy(C)
 if mode=='pure_GATE':a['templates'][-1]['proof'][0]['rule']='GATE_Q218'
 elif mode=='pure_wrong_falsum':next(t for t in a['terms']if t[0]=='NUM')[1]=0
 elif mode=='pure_wrong_direction':a['templates'][-1]['output']=a['templates'][-2]['output']
 elif mode=='old_GATE':c['templates'][59]['proof'][0]['rule']='GATE'
 elif mode=='missing_guard':c['templates'][59]['disequalities']=[]
 elif mode=='circular_wrapper':c['templates'][59]['proof'][1]['args'][0]='oldGateFromQ218'
 elif mode=='wrong_H3':
  r=next(r for s in c['templates']for r in s['proof']if r['rule']=='H3');r['args'][1:3]=r['args'][1:3][::-1]
 elif mode=='changed_interface':c['templates'][-1]['output']=c['templates'][-1]['parameters'][0]
 else:
  wrong=copy.deepcopy(K['map'][56]);wrong['new_id']=56
  try:assert C['templates'][wrong['new_id']]['name']==wrong['name']
  except AssertionError:negative.append(mode);continue
 try:adapter(a)if mode.startswith('pure_')else rebase(c)
 except(AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('bad Q218 artifact accepted',mode))
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_Q218_ADAPTER_REBASE_MAP_PASS','pins':PINS,
'pure_templates':59,'full_templates':95,'old_interfaces_and_rows_preserved':92,'gate_replacements':14,
'new_primitive_gate_rows':1,'adapter_tree_nodes':1176855,'wrapper_tree_nodes':sizes['oldGateFromQ218'],
'new_max_tree_nodes':max(sizes.values()),'new_numeric_depth':52,'negative_controls':negative,
'scope':'Finite symbolic adapter/library/source-map correctness. Constants are Q218-specific; no literal TM or kernel theorem.'}
(HERE/'q218-native-library-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
