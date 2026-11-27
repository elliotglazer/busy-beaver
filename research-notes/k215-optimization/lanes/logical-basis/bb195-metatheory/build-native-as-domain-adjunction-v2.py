"""Restrict the actual native adjunction witness to the fixed D-domain."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-q218-adjunction-exists-certificate.json';PIN='b027bd980db2bb635dcaa65a7b8fc22382a53ca8d8953bad97839ba99a95c7dd'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
prior=H/'build-native-q218-adjunction-exists.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='5aa8c2dd6e6d496f1f6ecb4cc2029eee300d1bc12391ded28fcd623af080750e'
mod=ast.parse(prior.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef) and n.name in ('vac','required','iff','nb')],type_ignores=[]),str(prior),'exec'))
def intro(p,q):
 h=hyp(I(nodes[p][2],N(nodes[q][2])))
 return abstract(h,mp(mp(h,p),q))
d,a,b,w,v=[T('VAR','ASAdjunction',name) for name in ('d','a','b','w','v')]
c=E(a,a);u=R(c,b);z=E(c,b)
def D(y):return Q(w,I(R(d,w),R(y,w)))
n=nb(u,b,v);r=R(z,u)
Ad=AND(I(I(N(R(a,u)),n),r),I(r,I(N(R(a,u)),n)))
AQ=Q(u,Ad);restricted=Q(u,I(D(u),Ad));P=AND(D(z),restricted)
ha=hyp(D(a));hAQ=hyp(AQ)
da_u=mp(call('domainBinderAlignment',d,a,w,u),ha)
dz_u=mp(mp(call('matchingBinderAdjunctionDomainClosure',d,a,b,z,u,v),hAQ),da_u)
dz_w=mp(call('domainBinderAlignment',d,z,u,w),dz_u)
rest=mp(lift(u,call('k',Ad,D(u))),hAQ)
point=abstract(ha,abstract(hAQ,intro(dz_w,rest)))
assert nodes[point][2]==I(D(a),I(AQ,P))
map_ex=mp(mp(call('conditionalExistentialMapWithVacuity',z,D(a),AQ,P),gen(z,point)),vac(D(a),z))
ha=hyp(D(a));hb=hyp(D(b))
result=mp(mp(map_ex,ha),call('nativeNeighborhoodAdjunctionExists',a,b,v))
closed=abstract(ha,abstract(hb,result))
assert nodes[closed][2]==I(D(a),I(D(b),EX(z,P)))
params=(d,a,b,w,v)
pointguards=[list(p) for p in sorted(required(point))]
new=[export('asDomainAdjunctionWitnessRestriction',params,point,diseq=pointguards)]
closedguards=[list(p) for p in sorted(required(closed))]
new.append(export('asDomainAdjunctionInstance',params,closed,diseq=closedguards))
paid=compose(vac(D(a),b),lift(b,closed))
forall_a=gen(a,paid)
assert nodes[forall_a][2]==Q(a,I(D(a),Q(b,I(D(b),EX(z,P)))))
guards=set(required(forall_a))
# Retain the source interpretation's syntactic separation explicitly.
for x,y in ((d,a),(d,b),(d,w),(w,a),(w,b),(a,b),(v,d),(v,w)):
 guards.add(tuple(sorted((x,y))))
new.append(export('asDomainAdjunctionAxiom',params,forall_a,diseq=[list(p) for p in sorted(guards)]))
cert=dict(base);cert.update(format='native-as-domain-adjunction-v1',templates=base['templates']+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN)
pout=H/'native-as-domain-adjunction-certificate.json'
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576
if pout.exists():assert pout.read_bytes()==raw
else:pout.write_bytes(raw)
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['check'];proved,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('missing_alignment_guard','missing_original_domain','reverse_domain_alignment','wrong_forall'):
 bad=copy.deepcopy(cert)
 if mode=='missing_alignment_guard':bad['templates'][-3]['disequalities']=[]
 elif mode=='missing_original_domain':bad['templates'][-2]['output']=I(D(b),EX(z,P))
 elif mode=='reverse_domain_alignment':
  rr=next(r for r in bad['templates'][-3]['proof'] if r['rule']=='CALL' and r['args'][0]=='domainBinderAlignment');rr['args'][1]=list(rr['args'][1]);rr['args'][1][-2:]=list(reversed(rr['args'][1][-2:]))
 else:bad['templates'][-1]['proof'][-1]['args'][0]=d
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
valuation={d:1,a:3,b:4,w:2,v:21444}
@lru_cache(None)
def label(i):
 if i in valuation:return valuation[i]
 t=terms[i]
 if t[0]=='NUM':return t[1]
 assert t[0] in ('I','R','E','Q')
 x,y=label(t[1]),label(t[2]);assert max(x.bit_length(),y.bit_length())<32
 if t[0]=='Q':x,y=y,x
 return 2*(x+y)*(x+y+1)+4*y+{'I':0,'Q':2,'R':1,'E':3}[t[0]]
checks=[[label(x),label(y)] for x,y in new[-1]['disequalities']];assert all(x!=y for x,y in checks)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in new},
 'negative_controls':negative,'source_guard_count':len(checks),'example_labels':{'d':1,'a':3,'b':4,'w':2,'c':label(c),'u':label(u),'z':label(z),'v':21444},'example_guard_values':checks,
 'scope':'Full D-restricted AS adjunction axiom at explicit native labels. Fixed arithmetic graph facts and source compiler remain separate.'}
pout=H/'native-as-domain-adjunction-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))

