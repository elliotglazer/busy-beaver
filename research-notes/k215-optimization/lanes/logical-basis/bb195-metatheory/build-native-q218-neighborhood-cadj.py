"""Exact finite raw-CADJ to R-neighborhood-CADJ conversion for Q218."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
parent=H/'native-r-only-library-q218.json';PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0;templates=list(base['templates'])
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
merges=[]
def merge(path,pin):
 assert hashlib.sha256(path.read_bytes()).hexdigest()==pin
 c=json.loads(path.read_text());mapping={}
 for i,t in enumerate(c['terms']):
  mapping[i]=T(t[0],mapping[t[1]],mapping[t[2]]) if t[0] in ('I','Q','R','E') else T(*t)
 added=[]
 for old in c['templates']:
  s=copy.deepcopy(old);s['parameters']=[mapping[i] for i in old['parameters']]
  s['output']=mapping[old['output']]
  for key in ('guards','disequalities'):s[key]=[[mapping[a],mapping[b]] for a,b in old.get(key,[])]
  if s['name'] in schemas:
   existing=schemas[s['name']]
   assert all(s[k]==existing.get(k,[]) for k in ('parameters','output','guards','disequalities'))
   continue
  for r in s['proof']:
   r['formula']=mapping[r['formula']];k=r['rule'];args=r['args']
   if k=='CALL':r['args']=[args[0],[mapping[x] for x in args[1]],args[2]]
   elif k=='MP':pass
   elif k=='GEN':r['args']=[mapping[args[0]],args[1]]
   elif k=='R8':r['args']=[*[mapping[x] for x in args[:4]],args[4]]
   else:
    assert k in ('H1','H2','H3','H4','H5','H6','SYM')
    r['args']=[mapping[x] for x in args]
  templates.append(s);schemas[s['name']]=s;added.append(s['name'])
 merges.append({'path':str(path.relative_to(W)),'sha256':pin,'added':added,'term_mapping':mapping})
merge(K/'native-neighborhood-equivalence.json','f54e616f22a62e3e83be91c18a76887781742684e99993be8947e9ad610a8cef')
merge(K/'native-neighborhood-congruence.json','821c5cb2718fd75dfcd17b921c26471d4a2cda9f0c407f7b71679565f42504b2')
merge(H/'native-raw-cadj-pointed-member-certificate.json','4882327099cc134fd6ac667022280f7129c94f249ec5364fc161fb9dd9f296c9')
merge(H/'native-e-neighborhood-cadj-bounds-certificate.json','9e67d9be6547a2c9cecd31a32088e73c4d0affb1730bedc1e872ece93d71b020')

def iff(a,b):return AND(I(a,b),I(b,a))
def nb(a,b,q):return AND(Q(q,iff(R(a,q),R(b,q))),Q(q,iff(R(q,a),R(q,b))))
def intro(p,q):
 h=hyp(I(nodes[p][2],N(nodes[q][2])))
 return abstract(h,mp(mp(h,p),q))
a,b,z,u,v=[T('VAR','NeighborhoodCADJ',name) for name in ('a','b','z','u','v')]
p=R(a,u);r=R(z,u);e=E(u,b);NN=nb(u,b,v)
M=AND(I(I(p,e),r),I(r,I(p,e)));HM=Q(u,M)
U=I(r,I(p,NN));L=I(N(p),r);J=I(NN,r);C=AND(I(I(p,NN),r),I(r,I(p,NN)))
point=call('rawCadjPointedMember',a,b,z,u)
nreverse=call('neighborhoodSymmetricNative',u,b,v)
column=call('neighborhoodColumnCongruence',z,b,u,v)
n_to_column=compose(nreverse,column)
r_to_j=mp(call('exchange',NN,R(z,b),r),n_to_column)
point_to_qj=compose(call('primitiveMembershipVacuity',z,b,u),lift(u,r_to_j))
h_to_qj=compose(point,point_to_qj)
assert nodes[h_to_qj][2]==I(HM,Q(u,J))
# The three pointwise bounds imply the exact desired iff, by classical logic.
hU=hyp(U);hL=hyp(L);hJ=hyp(J);hQ=hyp(I(p,NN));hnr=hyp(N(r));hnp=hyp(N(p))
np_bad=mp(hnr,mp(hL,hnp));pp=dne(abstract(hnp,np_bad))
r_bad=mp(hnr,mp(hJ,mp(hQ,pp)));rr=dne(abstract(hnr,r_bad))
q_r=abstract(hQ,rr)
local=abstract(hU,abstract(hL,abstract(hJ,intro(q_r,hU))))
assert nodes[local][2]==I(U,I(L,I(J,C)))
hH=hyp(HM)
qu=mp(call('rawCadjNeighborhoodUpperBound',a,b,z,u,v),hH)
ql=mp(call('rawCadjUnpointedLowerBound',a,b,z,u),hH)
qj=mp(h_to_qj,hH)
qc=forall_mp(u,qj,forall_mp(u,ql,forall_mp(u,qu,gen(u,local))))
converted=abstract(hH,qc)
assert nodes[converted][2]==I(HM,Q(u,C))
guards=[[u,z],[u,b],[v,z],[v,b],[v,u]]
new=[export('rawCadjNeighborhoodMatrix',(a,b,z,u,v),converted,diseq=guards)]
# Actual source instance, leaving only its probe label as a fresh parameter.
aa,bb,vv=[T('VAR','SourceNeighborhoodCADJ',name) for name in ('a','b','v')]
zz=E(aa,bb);uu=R(aa,bb)
raw=dne(neg_imp_right(neg_imp_right(call('oldGateFromQ218',aa,bb,vv))))
mat=call('rawCadjNeighborhoodMatrix',aa,bb,zz,uu,vv)
exmap=contra(lift(zz,contra(mat)));endpoint=mp(exmap,raw)
pp=R(aa,uu);rr=R(zz,uu);nn=nb(uu,bb,vv)
expected=EX(zz,Q(uu,AND(I(I(pp,nn),rr),I(rr,I(pp,nn)))))
assert nodes[endpoint][2]==expected
actual_guards=[[uu,zz],[uu,bb],[vv,zz],[vv,bb],[vv,uu],[vv,aa]]
new.append(export('sourceNeighborhoodCadj',(aa,bb,vv),endpoint,diseq=actual_guards))
c=dict(base);c.update(format='native-q218-neighborhood-cadj-v1',templates=templates+new,roots=[s['name'] for s in new],
 parent_certificate_sha256=PIN,merged_branches=[{k:v for k,v in m.items() if k!='term_mapping'} for m in merges])
pout=H/'native-q218-neighborhood-cadj-certificate.json';assert not pout.exists()
raw=(json.dumps(c,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;pout.write_bytes(raw)
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];proved,sizes,depths,counts=replay(c)
negative=[]
for mode in ('missing_point_freshness','missing_probe_freshness','wrong_source_gate_guard','wrong_new_point','wrong_final_quantifier'):
 bad=copy.deepcopy(c)
 if mode=='missing_point_freshness':bad['templates'][-2]['disequalities']=bad['templates'][-2]['disequalities'][1:]
 elif mode=='missing_probe_freshness':bad['templates'][-2]['disequalities']=bad['templates'][-2]['disequalities'][:-1]
 elif mode=='wrong_source_gate_guard':bad['templates'][-1]['disequalities']=bad['templates'][-1]['disequalities'][:-1]
 elif mode=='wrong_new_point':bad['templates'][-2]['output']=I(HM,Q(u,I(r,NN)))
 else:[r for r in bad['templates'][-1]['proof'] if r['rule']=='GEN'][-1]['args'][0]=aa
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in new},
 'negative_controls':negative,'scope':'Exact source Q218 raw CADJ becomes R-neighborhood CADJ. No IRR alias, no full AS adjunction yet.',
 'merged_branches':[{k:v for k,v in m.items() if k!='term_mapping'} for m in merges]}
pout=H/'native-q218-neighborhood-cadj-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
