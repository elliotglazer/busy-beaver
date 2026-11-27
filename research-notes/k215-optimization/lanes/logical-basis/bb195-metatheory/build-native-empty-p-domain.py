"""Consume exact P0 and supported-subset closure to construct an empty P relation."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-empty-gamma11-p0-certificate.json';PIN='d1ff17aa1193b15c8664d3b30e64927d89285a3a1c9a26ea2133947641ffa008'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};templates=list(base['templates']);nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
prior=H/'build-native-empty-row-supported-well.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
mod=ast.parse(prior.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef) and n.name in ('vac','required')],type_ignores=[]),str(prior),'exec'))
def import_root(path,pin,name):
 assert hashlib.sha256(path.read_bytes()).hexdigest()==pin
 other=json.loads(path.read_text());mapping={};oldnames={s['name']:s for s in other['templates']}
 for i,t in enumerate(other['terms']):mapping[i]=T(t[0],mapping[t[1]],mapping[t[2]]) if t[0] in ('I','Q','R','E') else T(*t)
 def one(n):
  old=oldnames[n];ss=copy.deepcopy(old);ss['parameters']=[mapping[i] for i in ss['parameters']];ss['output']=mapping[ss['output']]
  for key in ('guards','disequalities'):ss[key]=[[mapping[a],mapping[b]] for a,b in ss.get(key,[])]
  if n in schemas:
   assert all(ss[k]==schemas[n].get(k,[]) for k in ('parameters','output','guards','disequalities'));return
  for row in old['proof']:
   if row['rule']=='CALL':one(row['args'][0])
  for row in ss['proof']:
   row['formula']=mapping[row['formula']];args=row['args'];kind=row['rule']
   if kind=='CALL':row['args']=[args[0],[mapping[x] for x in args[1]],args[2]]
   elif kind in ('MP','CODE_ALIAS_R00'):pass
   elif kind=='GEN':row['args']=[mapping[args[0]],args[1]]
   elif kind=='R8':row['args']=[*[mapping[x] for x in args[:4]],args[4]]
   else:assert kind in ('H1','H2','H3','H4','H5','H6','SYM');row['args']=[mapping[x] for x in args]
  templates.append(ss);schemas[n]=ss
 one(name)
 return other,mapping
other,mapping=import_root(H/'native-empty-supported-subset-certificate.json','a3338054872fdf2839bb862761379229437eb6135f505c62f0fa848a35637b18','emptyRelationSupportedSubsetClosureFixed')
num=lambda n:T('NUM',n)
d,w,r,p,u,v,s,sc,support=[num(n) for n in (1,2,3,5,6,7,11,12,14)]
def D(x):return Q(w,I(R(d,w),R(x,w)))
def allD(x,A):return Q(x,I(D(x),A))
def right(p):return dne(neg_imp_right(p))
def intro(x,y):
 hh=hyp(I(nodes[x][2],N(nodes[y][2])))
 return abstract(hh,mp(mp(hh,x),y))
def map_imp(C,pf):
 A,B=terms[nodes[pf][2]][1:];h=hyp(I(C,A));hc=hyp(C)
 return abstract(h,abstract(hc,mp(pf,mp(h,hc))))
def map_allD(z,pf):return lift(z,map_imp(D(z),pf))
NR=base['definitions']['NoApp'];NS=base['definitions']['BoundNoApp'];P0=base['definitions']['P0_bound11'];Empty=base['definitions']['Empty_r'];Well=base['definitions']['WitnessWell']
Sub=mapping[other['definitions']['OtherSubsetOriginal']];WS=mapping[other['definitions']['OtherWell']]
trans=call('emptyInitialRelationHasP0Fixed');assert nodes[trans][2]==I(NS,P0)
trans=map_imp(Sub,trans);trans=map_imp(WS,trans);trans=map_allD(sc,trans);trans=map_allD(s,trans)
P=allD(s,allD(sc,I(WS,I(Sub,P0))))
proof=compose(call('emptyRelationSupportedSubsetClosureFixed'),trans);assert nodes[proof][2]==I(NR,P)
new=[export('emptyInitialRelationHasPFixed',(),proof,diseq=[list(a) for a in sorted(required(proof))])]
# Actual initial empty row and actual support-domain witness supply P nonemptiness.
S=AND(D(r),Empty);SupportBody=AND(D(support),AND(Well,AND(P,NR)));RowBody=AND(D(r),EX(support,SupportBody))
hs=hyp(S);hc=hyp(D(support));empty=right(hs);noapp=mp(call('emptyRowHasNoApplicationsFixed'),empty)
well=mp(call('emptyRowHasSupportedWellFixedSupport14'),empty);prop=mp(call('emptyInitialRelationHasPFixed'),noapp)
local=abstract(hs,abstract(hc,intro(hc,intro(well,intro(prop,noapp)))))
conditional=mp(mp(call('conditionalExistentialMapWithVacuity',support,S,D(support),SupportBody),gen(support,local)),vac(S,support))
source_support=call('asDomainNonempty',d,support,w)
hs=hyp(S);support_exists=mp(mp(conditional,hs),source_support)
rowmap=abstract(hs,intro(neg_imp_left(hs),support_exists));assert nodes[rowmap][2]==I(S,RowBody)
source_row=call('asDomainEmptyAxiom',d,r,p,w)
result=mp(contra(lift(r,contra(rowmap))),source_row);assert nodes[result][2]==EX(r,RowBody)
new.append(export('emptySupportedPRelationExistsFixed',(),result,diseq=[list(a) for a in sorted(required(result))]))
cert=dict(base);cert.update(format='native-empty-p-domain-v1',templates=templates+new,roots=[x['name'] for x in new],parent_certificate_sha256=PIN,subset_certificate_sha256='a3338054872fdf2839bb862761379229437eb6135f505c62f0fa848a35637b18',definitions={**base['definitions'],'SubsetOtherOriginal':Sub,'OtherWell':WS,'P_row3':P,'P_support_body':SupportBody,'P_row_body':RowBody})
alltemplates=list(cert['templates']);byname={s['name']:s for s in alltemplates};keep=set()
def visit(n):
 if n in keep:return
 keep.add(n)
 for row in byname[n]['proof']:
  if row['rule']=='CALL':visit(row['args'][0])
for n in cert['roots']:visit(n)
cert['templates']=[s for s in alltemplates if s['name'] in keep];cert['retained_input_template_indices']=[i for i,s in enumerate(alltemplates) if s['name'] in keep]
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['check']
proved,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('drop_P0','reverse_subset','wrong_candidate_quantifier','wrong_support_witness','drop_noapp','drop_guard'):
 bad=copy.deepcopy(cert);by={x['name']:x for x in bad['templates']}
 if mode=='drop_P0':by['emptyInitialRelationHasPFixed']['output']=I(NR,allD(s,allD(sc,I(WS,I(Sub,NS)))))
 elif mode=='reverse_subset':by['emptyInitialRelationHasPFixed']['output']=I(NR,allD(s,allD(sc,I(WS,I(NS,P0)))))
 elif mode=='wrong_candidate_quantifier':by['emptyInitialRelationHasPFixed']['output']=I(NR,allD(sc,allD(s,I(WS,I(Sub,P0)))))
 elif mode=='wrong_support_witness':
  rr=next(x for x in by['emptySupportedPRelationExistsFixed']['proof'] if x['rule']=='CALL' and x['args'][0]=='asDomainNonempty');rr['args']=[rr['args'][0],[d,s,w],rr['args'][2]]
 elif mode=='drop_noapp':by['emptyInitialRelationHasPFixed']['output']=P
 else:by['emptySupportedPRelationExistsFixed']['disequalities']=by['emptySupportedPRelationExistsFixed']['disequalities'][1:]
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
for ss in new:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities'])
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576,len(raw)
pout=H/'native-empty-p-domain-certificate.json';assert not pout.exists();pout.write_bytes(raw)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,'subset_sha256':cert['subset_certificate_sha256'],'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(cert['templates']),'templates_before_prune':len(alltemplates),'roots':{ss['name']:{'compact_rows':len(ss['proof']),'primitive_tree_nodes':sizes[ss['name']],'tree_depth':depths[ss['name']],'constant_guard_count':len(ss['disequalities'])} for ss in new},'negative_controls':negative,'scope':'Exact P=sub(P0) emptiness closure and actual initial supported empty P witness. No U, cardinal D, J or Zero claim.'}
pout=H/'native-empty-p-domain-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
