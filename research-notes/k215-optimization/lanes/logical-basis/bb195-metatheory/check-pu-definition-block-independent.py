"""Independent binding and source-identity audit for reusable P/U definitions."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,importlib.util,json
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
pins={'block':(K/'pu-definition-block-v1.json','576220ca82806a43fd7e237924b2524ba83d948b922b7af66823217df86d3d56'),'P0':(H/'native-empty-gamma11-p0-certificate.json','d1ff17aa1193b15c8664d3b30e64927d89285a3a1c9a26ea2133947641ffa008'),'P':(H/'native-empty-p-domain-certificate.json','845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042'),'U':(W/'review/q218-u-integration/native-empty-p-u-domain-certificate.json','0c49267cd2c5deaf6035cbbe401f41c68029a63381106523a6d110e41f532694'),'base':(H/'native-empty-supported-row-certificate.json','abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b')}
data={}
for k,(p,h) in pins.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h;data[k]=json.loads(p.read_text())
C=data['block'];pool={};terms=[];state_count=0
# Independent de Bruijn reader; only formula positions treat NUM1 as falsity.
def intern(t):
 if t not in pool:
  assert len(terms)<100000
  pool[t]=len(terms);terms.append(t)
 return pool[t]
F=intern(('F',))
def I(a,b):return intern(('I',a,b))
def N(a):return I(a,F)
def And(a,b):return N(I(a,N(b)))
def RR(a,b):return intern(('R',a,b))
def QQ(a):return intern(('Q',a))
def V(x):return intern(('V',x))
def B(x):return intern(('B',x))
def reader(ts):
 @lru_cache(None)
 def canonical(i,env=()):
  global state_count
  state_count+=1;assert state_count<500000
  t=ts[i]
  if t[0]=='NUM':assert t==['NUM',1];return F
  if t[0]=='R':
   vs=[]
   for a in t[1:]:
    assert ts[a][0]=='NUM' and type(ts[a][1])is int and ts[a][1]>0
    x=ts[a][1];vs.append(B(env.index(x)) if x in env else V(x))
   return RR(*vs)
  if t[0]=='I':return I(canonical(t[1],env),canonical(t[2],env))
  assert t[0]=='Q' and ts[t[1]][0]=='NUM' and type(ts[t[1]][1])is int
  return QQ(canonical(t[2],(ts[t[1]][1],)+env))
 @lru_cache(None)
 def fv(i):
  t=ts[i]
  if t[0]=='NUM':assert t==['NUM',1];return frozenset()
  if t[0]=='R':return frozenset(ts[a][1] for a in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 return canonical,fv
for j,t in enumerate(C['terms']):
 assert t[0] in ('NUM','I','R','Q')
 if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>0
 else:assert len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:])
cc,cf=reader(C['terms']);nc={k:reader(v['terms'])[0] for k,v in data.items() if k!='block'}
comparisons=[]
for k,root in (('P0','P0_bound11'),('P','P_row3'),('U','U_row3')):
 assert cc(C['roots'][root])==nc[k](data[k]['definitions'][root]);comparisons.append(root)
for j in range(11):
 assert cc(C['gamma_clauses_bound11'][j])==nc['P0'](data['P0']['definitions']['GammaClauses'][j]);comparisons.append('GammaClause'+str(j))
# The wrappers are independently built, not taken from the producer API.
def dom(x):return QQ(I(RR(V(1),B(0)),RR(V(x),B(0))))
Well=nc['base'](data['base']['definitions']['Well_rc']);Guard=And(dom(3),And(dom(4),Well))
P=nc['P'](data['P']['definitions']['P_row3']);U=nc['U'](data['U']['definitions']['U_row3'])
assert cc(C['roots']['PDomain_row3support4'])==And(Guard,P);comparisons.append('PDomain')
assert cc(C['roots']['UDomain_row3support4'])==And(Guard,And(P,U));comparisons.append('UDomain')
fvs={'P0_bound11':{1,11},'P_row3':{1,3},'U_row3':{1,3},'PDomain_row3support4':{1,3,4},'UDomain_row3support4':{1,3,4}}
for root,expected in fvs.items():assert cf(C['roots'][root])==expected
expander=K/'expand_pu_definition_block_v1.py';EP='e2babb3a6b82bc3d8a9a4b6d9d161d302fa3bf5e83ecf64cff26c36fee9a93d8';assert hashlib.sha256(expander.read_bytes()).hexdigest()==EP
bp=K/'expand_supported_definition_block_v1.py';assert hashlib.sha256(bp.read_bytes()).hexdigest()=='f89cc489e62d94443b1608da5dcb26dc5917a6b9ac008a9cfa018da2434ed51b'
spec=importlib.util.spec_from_file_location('independent_pu_probe',expander);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
# Bounded probes change the fresh-name floor/probe and support, retaining meaning.
probes=[]
for free,probe,pair in [([1,3,4,11,12,83],8192,(3,4)),([1,3,4,11,12],4096,(3,12)),([1,3,4,11,12],4096,(3,3))]:
 e=m.PUExpander(free,probe=probe,seconds=5);pr=e.P(pair);ur=e.U(pair);rc,rf=reader(e.terms)
 assert rc(pr)==P and rc(ur)==U and rf(pr)==rf(ur)=={1,3};probes.append({'pair':pair,'probe':probe,'nodes':len(e.terms)})
# Independently re-label free parameters of actual native Gamma bodies only.
@lru_cache(None)
def relabel_free(a,pairs):
 mp=dict(pairs);t=terms[a]
 if t[0]=='V':return V(mp.get(t[1],t[1]))
 if t[0] in ('F','B'):return a
 return intern((t[0],*(relabel_free(x,pairs) for x in t[1:])))
e=m.PUExpander([1,3,4,6,7,11,12,15,16],seconds=5)
params=[((3,4),),((3,4),),((3,4),(11,12)),((3,4),(11,12)),(),(15,16),((3,4),),((3,4),),((3,4),(11,12)),((3,4),(11,12)),((3,4),(11,12))]
roots=[e.Gamma(j,6,7,params[j]) for j in range(11)];ec,_=reader(e.terms)
ren=tuple(sorted({20:3,22:11,24:3,26:11,28:15,29:16}.items()))
for j,root in enumerate(roots):assert ec(root)==relabel_free(nc['P0'](data['P0']['definitions']['Gamma11'][j]),ren)
negative=[]
for label,fn in [('gamma_index',lambda:e.Gamma(11,6,7,())),('wrong_signature',lambda:e.Gamma(5,6,7,((3,4),(11,12)))),('missing_support',lambda:e.Gamma(0,6,7,((3,),))),('foreign_label',lambda:e.Gamma(5,6,7,(999,16))),('depth_limit',lambda:m.PUExpander([1,3,4],depth_cap=2).U((3,4))),('probe_limit',lambda:m.PUExpander([1,3,4],probe=5).U((3,4)))]:
 try:fn()
 except (ValueError,m.m.Limit,TypeError):negative.append(label)
 else:raise AssertionError(label)
# Formula-identity controls deliberately use otherwise valid DAG roots.
assert cc(C['roots']['UDomain_row3support4'])!=And(Guard,U);negative.append('omit_P_domain_guard')
assert cc(C['roots']['UDomain_row3support4'])!=And(P,U);negative.append('omit_initial_relation_guard')
assert cc(C['roots']['U_row3'])!=cc(C['roots']['P_row3']);negative.append('replace_union_with_P')
assert cc(C['gamma_clauses_bound11'][0])!=cc(C['gamma_clauses_bound11'][1]);negative.append('swap_positive_negative_Gamma')
# Document the constructor's admissible-config precondition separately.
bad=m.PUExpander([1,3,4],probe=4096.5);bad.Nb(3,4)
assert any(t[0]=='NUM' and type(t[1])is not int for t in bad.terms)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EXACT_PU_DEFINITION_PASS_FOR_NATURAL_CONFIG','pins':{k:h for k,(p,h) in pins.items()},'expander_sha256':EP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'saved_nodes':len(C['terms']),'canonical_nodes':len(terms),'canonical_states':state_count,'accepted_comparisons':comparisons,'literal_Gamma_checks':11,'bounded_hygiene_probes':probes,'negative_controls':negative,'free_labels':{k:sorted(v) for k,v in fvs.items()},'api_boundary':'probe must be a natural integer; code does not reject float probe before NUM creation. Saved and tested natural configurations satisfy this precondition.','scope':'Exact source and alpha-equivalent reusable P/U definitions, not native alpha certificates or D/J/delta_Q/E0.'}
out=H/'pu-definition-block-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
