"""Assemble an actual native adjunction witness from complement and CADJ suppliers."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-q218-neighborhood-cadj-certificate.json';PIN='f8a7a36dc8e3eea65d6f5515a126f1c62835d6a884e48e026d9d86cd11f9d3cd'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0;templates=list(base['templates'])
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0);merges=[]
def merge(name,pin):
 path=H/name;assert hashlib.sha256(path.read_bytes()).hexdigest()==pin
 data=json.loads(path.read_text());mapping={};added=[]
 for i,t in enumerate(data['terms']):mapping[i]=T(t[0],mapping[t[1]],mapping[t[2]]) if t[0] in ('I','Q','R','E') else T(*t)
 for old in data['templates']:
  s=copy.deepcopy(old);s['parameters']=[mapping[i] for i in old['parameters']];s['output']=mapping[old['output']]
  for key in ('guards','disequalities'):s[key]=[[mapping[a],mapping[b]] for a,b in old.get(key,[])]
  if s['name'] in schemas:
   assert all(s[k]==schemas[s['name']].get(k,[]) for k in ('parameters','output','guards','disequalities'));continue
  for r in s['proof']:
   r['formula']=mapping[r['formula']];k=r['rule'];args=r['args']
   if k=='CALL':r['args']=[args[0],[mapping[x] for x in args[1]],args[2]]
   elif k in ('MP','CODE_ALIAS_R00'):pass
   elif k=='GEN':r['args']=[mapping[args[0]],args[1]]
   elif k=='R8':r['args']=[*[mapping[x] for x in args[:4]],args[4]]
   else:
    assert k in ('H1','H2','H3','H4','H5','H6','SYM');r['args']=[mapping[x] for x in args]
  templates.append(s);schemas[s['name']]=s;added.append(s['name'])
 merges.append({'file':name,'sha256':pin,'added':added})
merge('native-positive-complement-certificate.json','a6b45372c1d9a252d12f10410f3f2e5d47687852af5c5f0f18d0e4ece0984cb5')
merge('native-matching-binder-adjunction-certificate.json','ce9ea11ccb803880887645f563a9e8b606c23d4f048c5db7389cc11a13229a9a')
merge('native-complement-domain-binder-alignment-certificate.json','913f12a785209fec270615c557c19486a5d72edf1a04734d6654f463a3e04708')

# Finite conditional existential map with its vacuity premise fully explicit.
z,h,A,B=[T('VAR','ConditionalExistsMap',name) for name in ('z','h','A','B')]
imp=I(h,I(A,B));hp=hyp(imp);hh=hyp(h);hnb=hyp(N(B));ha=hyp(A)
local=abstract(hp,abstract(hh,abstract(hnb,abstract(ha,mp(hnb,mp(mp(hp,hh),ha))))))
assert nodes[local][2]==I(imp,I(h,I(N(B),N(A))))
hq=hyp(Q(z,imp));hv=hyp(I(h,Q(z,h)));hh=hyp(h);hex=hyp(EX(z,A));hqnb=hyp(Q(z,N(B)))
qh=mp(hv,hh)
qna=forall_mp(z,hqnb,forall_mp(z,qh,forall_mp(z,hq,gen(z,local))))
false=mp(hex,qna)
out=abstract(hq,abstract(hv,abstract(hh,abstract(hex,abstract(hqnb,false)))))
assert nodes[out][2]==I(Q(z,imp),I(I(h,Q(z,h)),I(h,I(EX(z,A),EX(z,B)))))
new=[export('conditionalExistentialMapWithVacuity',(z,h,A,B),out)]

@lru_cache(None)
def vac(A,k):
 if A==F:return call('falsityVacuity',k)
 t=terms[A]
 if t[0]=='R':return call('primitiveMembershipVacuity',t[1],t[2],k)
 if t[0]=='I':return mp(mp(call('implicationVacuityQuantifiedAntecedent',k,t[1],t[2]),gen(k,vac(t[1],k))),vac(t[2],k))
 assert t[0]=='Q'
 return mp(call('quantifierVacuityQuantifiedInput',t[1],k,t[2]),gen(t[1],vac(t[2],k)))
def iff(P,Qq):return AND(I(P,Qq),I(Qq,P))
def nb(a,b,v):return AND(Q(v,iff(R(a,v),R(b,v))),Q(v,iff(R(v,a),R(v,b))))
@lru_cache(None)
def required(p):
 kind,args,form,hyps=nodes[p];assert not hyps
 if kind=='CALL':
  old=schemas[args[0]];mapping=tuple(zip(old['parameters'],args[1]));assert not old['guards']
  return frozenset(tuple(sorted((inst(a,mapping),inst(b,mapping)))) for a,b in old.get('disequalities',[]))
 if kind=='MP':return required(args[0])|required(args[1])
 if kind=='GEN':return required(args[1])
 assert kind in ('H1','H2','H3','H4','H5','H6','SYM')
 return frozenset()

a,b,v=[T('VAR','NativeAdjunction','a'),T('VAR','NativeAdjunction','b'),T('VAR','NativeAdjunction','v')]
c=E(a,a);s=R(a,a);u=R(c,b);z=E(c,b)
Comp=AND(I(N(R(a,s)),R(c,s)),I(R(c,s),N(R(a,s))))
HC=Q(s,Comp)
n=nb(u,b,v);r=R(z,u)
HD=Q(u,AND(I(I(R(c,u),n),r),I(r,I(R(c,u),n))))
HA=Q(u,AND(I(I(N(R(a,u)),n),r),I(r,I(N(R(a,u)),n))))
Goal=EX(z,HA)
align=call('complementBinderAlignment',a,c,s,u)
match=call('matchingBinderAdjunction',a,b,c,z,u,v)
hc_hd_ha=compose(align,match);assert nodes[hc_hd_ha][2]==I(HC,I(HD,HA))
underhc=mp(mp(call('conditionalExistentialMapWithVacuity',z,HC,HD,HA),gen(z,hc_hd_ha)),vac(HC,z))
hc=hyp(HC);goal=mp(mp(underhc,hc),call('sourceNeighborhoodCadj',c,b,v))
hc_goal=abstract(hc,goal);assert nodes[hc_goal][2]==I(HC,Goal)
elim=mp(mp(call('existsElimQuantifiedVacuity',c,HC,Goal),gen(c,vac(Goal,c))),gen(c,hc_goal))
endpoint=mp(elim,call('nativePositiveComplementExists',a))
assert nodes[endpoint][2]==Goal
ne=[list(p) for p in sorted(required(endpoint))];assert all(a!=b for a,b in ne)
new.append(export('nativeNeighborhoodAdjunctionExists',(a,b,v),endpoint,diseq=ne))
cert=dict(base);cert.update(format='native-q218-adjunction-exists-v1',templates=templates+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN,merged_branches=merges)
pout=H/'native-q218-adjunction-exists-certificate.json';assert not pout.exists()
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;pout.write_bytes(raw)
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['check'];proved,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('missing_vacuity_premise','missing_guard','wrong_complement_instance','wrong_goal'):
 bad=copy.deepcopy(cert)
 if mode=='missing_vacuity_premise':
  ss=bad['templates'][-2];root=ss['output'];outer=terms[root];inside=terms[outer[2]];ss['output']=I(outer[1],inside[2])
 elif mode=='missing_guard':bad['templates'][-1]['disequalities']=bad['templates'][-1]['disequalities'][1:]
 elif mode=='wrong_complement_instance':
  rr=next(r for r in bad['templates'][-1]['proof'] if r['rule']=='CALL' and r['args'][0]=='nativePositiveComplementExists');rr['args'][1]=[b]
 else:bad['templates'][-1]['output']=EX(z,HD)
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
# Small label-only arithmetic check; never evaluate formula/proof numerals.
valuation={a:1,b:2,v:936}
@lru_cache(None)
def label(i):
 if i in valuation:return valuation[i]
 t=terms[i]
 if t[0]=='NUM':return t[1]
 assert t[0] in ('I','R','E','Q')
 x,y=label(t[1]),label(t[2]);assert max(x.bit_length(),y.bit_length())<32
 if t[0]=='Q':x,y=y,x
 return 2*(x+y)*(x+y+1)+4*y+{'I':0,'Q':2,'R':1,'E':3}[t[0]]
checkguards=[[label(x),label(y)] for x,y in ne];assert all(x!=y for x,y in checkguards)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in new},
 'negative_controls':negative,'guard_count':len(ne),'example_labels':{'a':1,'b':2,'c':label(c),'s':label(s),'u':label(u),'z':label(z),'v':936},'example_guard_values':checkguards,
 'scope':'Actual neighborhood-adjunction witness, with explicit numeric-label guards. D-domain restriction and arithmetic graphs remain separate.'}
pout=H/'native-q218-adjunction-exists-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
