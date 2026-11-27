"""Native supported empty-filter witness, with an arbitrary matrix parameter."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-empty-supported-row-certificate.json';PIN='abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};templates=list(base['templates']);nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
prior=H/'build-native-empty-row-supported-well.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
mod=ast.parse(prior.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef) and n.name in ('vac','required')],type_ignores=[]),str(prior),'exec'))
num=lambda n:T('NUM',n)
d,w,r,c,p,u,v,br,sc=[num(n) for n in (1,2,3,4,5,6,7,11,14)]
def D(x):return Q(w,I(R(d,w),R(x,w)))
def allD(x,A):return Q(x,I(D(x),A))
def right(x):return dne(neg_imp_right(x))
def intro(x,y):
 hh=hyp(I(nodes[x][2],N(nodes[y][2])))
 return abstract(hh,mp(mp(hh,x),y))
@lru_cache(None)
def rename(A,pairs):
 m=dict(pairs)
 if A in m:return m[A]
 t=terms[A]
 if t[0] in ('NUM','VAR'):return A
 return T(t[0],rename(t[1],pairs),rename(t[2],pairs))
def import_roots(path,pin,names,replace=(),suffix=''):
 assert hashlib.sha256(path.read_bytes()).hexdigest()==pin
 other=json.loads(path.read_text());mapping={};repl=dict(replace)
 for i,t in enumerate(other['terms']):
  mapping[i]=T('NUM',repl.get(t[1],t[1])) if t[0]=='NUM' else T(t[0],mapping[t[1]],mapping[t[2]]) if t[0] in ('I','Q','R','E') else T(*t)
 for old in other['templates']:
  if old['name'] not in names:continue
  ss=copy.deepcopy(old);ss['name']=old['name']+suffix
  ss['parameters']=[mapping[a] for a in old['parameters']];ss['output']=mapping[old['output']]
  for key in ('guards','disequalities'):ss[key]=[[mapping[a],mapping[b]] for a,b in old.get(key,[])]
  for row in ss['proof']:
   row['formula']=mapping[row['formula']];args=row['args'];kind=row['rule']
   if kind=='CALL':row['args']=[args[0]+suffix if args[0] in names else args[0],[mapping[a] for a in args[1]],args[2]]
   elif kind in ('MP','CODE_ALIAS_R00'):pass
   elif kind=='GEN':row['args']=[mapping[args[0]],args[1]]
   elif kind=='R8':row['args']=[*[mapping[a] for a in args[:4]],args[4]]
   else:assert kind in ('H1','H2','H3','H4','H5','H6','SYM');row['args']=[mapping[a] for a in args]
  assert ss['name'] not in schemas;templates.append(ss);schemas[ss['name']]=ss
import_roots(H/'native-as-domain-nonempty-certificate.json','8bebd7a3e8f9246074688ecec2c35e646d119305b8bebc2dd53d8775128753e2',{'asDomainContainsParameter','asDomainEqualityWitnessTransport','asDomainNonempty'})
import_roots(H/'native-q218-adjunction-exists-certificate.json','b027bd980db2bb635dcaa65a7b8fc22382a53ca8d8953bad97839ba99a95c7dd',{'conditionalExistentialMapWithVacuity'})
import_roots(H/'native-empty-row-supported-well-certificate.json','e19d053cbe3fbdd49ef85000a8e6992bc0b5d5968e075240a24ad5c6b8badee8',{'emptyRowHasSupportedWellFixed'},((4,14),),'Support14')
AR=base['definitions']['App_ruv'];NR=base['definitions']['NoApp'];Empty=base['definitions']['Empty_r']
AB=rename(AR,((r,br),));NB=rename(NR,((r,br),));Well=rename(base['definitions']['Well_rc'],((c,sc),))
G=T('VAR','emptyFilter','G');Filtered=AND(AB,G);Iff=AND(I(AR,Filtered),I(Filtered,AR))
hnb=hyp(N(AB));hnr=hyp(N(AR));ha=hyp(AR)
fwd=abstract(ha,explode(mp(hnr,ha),Filtered));hf=hyp(Filtered)
rev=abstract(hf,explode(mp(hnb,neg_imp_left(hf)),AR))
point=abstract(hnb,abstract(hnr,intro(fwd,rev)))
def guarded_all_binary(q,A,B,C,pf):
 hA=hyp(I(D(q),A));hB=hyp(I(D(q),B));hd=hyp(D(q))
 out=mp(mp(pf,mp(hA,hd)),mp(hB,hd));curried=abstract(hA,abstract(hB,abstract(hd,out)))
 qA=hyp(allD(q,A));qB=hyp(allD(q,B))
 result=forall_mp(q,qB,forall_mp(q,qA,gen(q,curried)))
 return abstract(qA,abstract(qB,result))
atv=guarded_all_binary(v,N(AB),N(AR),Iff,point)
atu=guarded_all_binary(u,allD(v,N(AB)),allD(v,N(AR)),allD(v,Iff),atv)
Filter=allD(u,allD(v,Iff));assert nodes[atu][2]==I(NB,I(NR,Filter))
new=[export('emptyApplicationsGiveArbitraryFilterFixed',(G,),atu,diseq=[list(a) for a in sorted(required(atu))])]
S=AND(D(r),Empty);HH=AND(NB,S);SupportBody=AND(D(sc),AND(Well,Filter));RowBody=AND(D(r),EX(sc,SupportBody))
hh=hyp(HH);hds=hyp(D(sc));hs=right(hh);empty=right(hs)
well=mp(call('emptyRowHasSupportedWellFixedSupport14'),empty)
nr=mp(call('emptyRowHasNoApplicationsFixed'),empty)
filtered=mp(mp(call('emptyApplicationsGiveArbitraryFilterFixed',G),neg_imp_left(hh)),nr)
local=abstract(hh,abstract(hds,intro(hds,intro(well,filtered))))
assert nodes[local][2]==I(HH,I(D(sc),SupportBody))
map_support=mp(mp(call('conditionalExistentialMapWithVacuity',sc,HH,D(sc),SupportBody),gen(sc,local)),vac(HH,sc))
support_source=call('asDomainNonempty',d,sc,w);assert nodes[support_source][2]==EX(sc,D(sc))
hnb=hyp(NB);hs=hyp(S)
support_exists=mp(mp(map_support,intro(hnb,hs)),support_source)
row_local=abstract(hnb,abstract(hs,intro(neg_imp_left(hs),support_exists)))
assert nodes[row_local][2]==I(NB,I(S,RowBody))
map_row=mp(mp(call('conditionalExistentialMapWithVacuity',r,NB,S,RowBody),gen(r,row_local)),vac(NB,r))
row_source=call('asDomainEmptyAxiom',d,r,p,w);assert nodes[row_source][2]==EX(r,S)
hnb=hyp(NB);result=abstract(hnb,mp(mp(map_row,hnb),row_source))
assert nodes[result][2]==I(NB,EX(r,RowBody))
new.append(export('emptySupportedArbitraryFilterExistsFixed',(G,),result,diseq=[list(a) for a in sorted(required(result))]))
cert=dict(base);cert.update(format='native-empty-supported-arbitrary-filter-v1',templates=templates+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN,
 definitions={**base['definitions'],'BoundApp':AB,'BoundNoApp':NB,'WitnessWell':Well,'FilterMatrixParameter':G,'FilterIdentity':Filter,'FilterSupportBody':SupportBody,'FilterRowBody':RowBody},labels={**base['labels'],'bound_row':11,'filter_support':14})
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['check'];proved,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('drop_bound_empty','wrong_support_source','wrong_empty_source','wrong_bound_app','wrong_exists_binder','drop_guard'):
 bad=copy.deepcopy(cert)
 if mode=='drop_bound_empty':bad['templates'][-1]['output']=EX(r,RowBody)
 elif mode=='wrong_support_source':
  rr=next(x for x in bad['templates'][-1]['proof'] if x['rule']=='CALL' and x['args'][0]=='asDomainNonempty');rr['args']=[rr['args'][0],[rr['args'][1][0],c,rr['args'][1][2]],rr['args'][2]]
 elif mode=='wrong_empty_source':
  rr=next(x for x in bad['templates'][-1]['proof'] if x['rule']=='CALL' and x['args'][0]=='asDomainEmptyAxiom');rr['args']=[rr['args'][0],[rr['args'][1][0],br,*rr['args'][1][2:]],rr['args'][2]]
 elif mode=='wrong_bound_app':bad['templates'][-2]['output']=I(NR,I(NR,Filter))
 elif mode=='wrong_exists_binder':
  rr=next(x for x in bad['templates'][-1]['proof'] if x['rule']=='CALL' and x['args'][0]=='conditionalExistentialMapWithVacuity');rr['args']=[rr['args'][0],[u,*rr['args'][1][1:]],rr['args'][2]]
 else:bad['templates'][-1]['disequalities']=bad['templates'][-1]['disequalities'][1:]
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
for ss in new:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities'])
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576
pout=H/'native-empty-supported-filter-certificate.json';assert not pout.exists();pout.write_bytes(raw)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(cert['templates']),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'constant_guard_count':len(s['disequalities'])} for s in new},'negative_controls':negative,
 'scope':'Actual D-nonempty and AS-empty witnesses construct supported filter for arbitrary formula code G. Frozen Gamma11 instantiation and P/U/D/J claims remain separate.'}
pout=H/'native-empty-supported-filter-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))

