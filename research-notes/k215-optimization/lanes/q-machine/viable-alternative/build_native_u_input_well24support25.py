"""Finite checked reconstruction of the exact U input Well conversion."""
from pathlib import Path
from functools import lru_cache
import json,hashlib,copy,ast,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
pins={'source':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),'parent':(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),'x0':(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),'outer':(H/'native-old-u-four-outer-linked-certificate.json','d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535')}
data={}
for k,(p,pin)in pins.items():
 raw=p.read_bytes();assert len(raw)<3*1048576;assert hashlib.sha256(raw).hexdigest()==pin;data[k]=json.loads(raw)
O,P,X,U=[data[k]for k in('source','parent','x0','outer')]
# A genuine finite permutation, not the noninjective map n -> n-2 everywhere.
sigma={24:33,25:34,**{n:n-2 for n in range(26,35)}};assert set(sigma)==set(sigma.values())and len(sigma)==11
assert all(sigma.get(t[1],t[1])==t[1]for t in P['terms']if t[0]=='NUM')
assert O['templates'][:97]==P['templates']and O['terms'][:len(P['terms'])]==P['terms']
terms=copy.deepcopy(P['terms']);ix={tuple(t):i for i,t in enumerate(terms)}
def mk(*z):
 if z not in ix:assert len(terms)<50000;ix[z]=len(terms);terms.append(list(z))
 return ix[z]
trans=[]
for j,t in enumerate(O['terms']):
 if t[0]=='NUM':z=('NUM',sigma.get(t[1],t[1]))
 elif t[0]=='VAR':z=tuple(t)
 else:assert t[0]in('I','Q','R','E')and t[1]<j and t[2]<j;z=(t[0],trans[t[1]],trans[t[2]])
 trans.append(mk(*z))
assert trans[:len(P['terms'])]==list(range(len(P['terms'])))
namemap={'oldWell26Support27ToActual9850':'oldWell24Support25ToActual9788','actual9850ToOldWell26Support27':'actual9788ToOldWell24Support25'}
added=[]
for sc in O['templates'][97:]:
 z=copy.deepcopy(sc);z['name']=namemap[sc['name']];z['parameters']=[trans[j]for j in sc['parameters']];z['output']=trans[sc['output']]
 for key in('guards','disequalities'):z[key]=[[trans[j]for j in pair]for pair in sc[key]]
 for r in z['proof']:
  r['formula']=trans[r['formula']];a=r['args'];k=r['rule']
  if k=='CALL':r['args']=[namemap.get(a[0],a[0]),[trans[j]for j in a[1]],a[2]]
  elif k=='GEN':r['args']=[trans[a[0]],a[1]]
  elif k=='MP':pass
  elif k=='R8':r['args']=[*[trans[j]for j in a[:4]],a[4]]
  else:assert k in('H1','H2','H3','H4','H5','H6','SYM','GATE_Q218');r['args']=[trans[j]for j in a]
 added.append(z)
assert len(added)==2
# Canonical term import independently verifies both endpoints against the exact
# accepted outer-U endpoint and the actual literal C2 U antecedent.
def imp(j):assert terms[j][0]=='I';return terms[j][1:]
def import_(c,i):
 @lru_cache(None)
 def go(j):
  t=c['terms'][j];return mk(*t)if t[0]in('NUM','VAR')else mk(t[0],go(t[1]),go(t[2]))
 return go(i)
A=trans[O['definitions']['OldWell26Support27']];B=trans[O['definitions']['ActualWell9850']]
assert A==import_(U,U['definitions']['AlignedOldWellS']);assert B==import_(X,9788)
@lru_cache(None)
def fv(i):
 t=terms[i]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(terms[j][1]for j in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{terms[t[1]][1]}
assert fv(A)==fv(B)=={1,24,25}
q=import_(X,13199)
for label in(24,25):
 t=terms[q];assert t[0]=='Q'and terms[t[1]]==['NUM',label];_,q=imp(t[2])
assert imp(q)[0]==B
assert added[0]['output']==mk('I',A,B)and added[1]['output']==mk('I',B,A)
for s in added:
 assert not(s['parameters']or s['guards']);assert all(terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]for a,b in s['disequalities'])
cert={**P,'format':'native-u-input-well24support25-reconstruction-v1','templates':P['templates']+added,'terms':terms,'roots':[s['name']for s in added],'parent_certificate_sha256':pins['parent'][1],'source_certificate_sha256':pins['source'][1],'finite_label_permutation':sigma,'source_outer_alpha_sha256':pins['outer'][1],'actual_U_source_term':13199,'actual_well_source_term':9788,'definitions':{'OldWell24Support25':A,'ActualWell9788':B},'meaning':'Every native row of the concrete Well supplier is rebuilt under an injective finite label permutation and replayed. Exact antecedent Well of actual C2 U, with free24/25, bidirectionally. No general substitution rule, P/U closure or kernel claim.'}
rp=M/'check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert);assert len(done)==99 and not counts.get('CODE_ALIAS_R00',0)
negative=[]
for mode in('open_HYP','self_MP','bad_GEN','missing_guard_forward','missing_guard_reverse','wrong_primitive_argument','stale_fixed_CALL','bad_endpoint'):
 assert time.monotonic()-start<25;bad=copy.deepcopy(cert);s=bad['templates'][-2]
 if mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='self_MP':
  j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='bad_GEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=ix['NUM',24]
 elif mode=='missing_guard_forward':del s['disequalities'][0]
 elif mode=='missing_guard_reverse':del bad['templates'][-1]['disequalities'][0]
 elif mode=='wrong_primitive_argument':next(r for r in s['proof']if r['rule']=='SYM')['args'].reverse()
 elif mode=='stale_fixed_CALL':next(r for r in s['proof']if r['rule']=='CALL')['args'][0]='oldWell26Support27ToActual9850'
 else:s['output']=B
 try:replay(bad)
 except(AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(H/'native-u-input-well24support25-certificate.json').open('xb')as f:f.write(raw)
report={'status':'FINITE_NATIVE_U_INPUT_WELL_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'rebuilt_rows':sum(len(s['proof'])for s in added),'source_pins':{k:h for k,(p,h)in pins.items()},'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]}for s in added},'free_labels':sorted(fv(A)),'old_outer_link_term':U['definitions']['AlignedOldWellS'],'actual_U_well_term':9788,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
with(H/'native-u-input-well24support25-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
