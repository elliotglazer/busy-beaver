"""Specific R-only complement/domain binder alignment by closed native proofs."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-r-only-library-q218.json';PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
def align(A,s,t):
 e=E(t,s)
 @lru_cache(None)
 def transport(C):
  if C==F:
   identity=call('conditionalIdentity',e,F);return F,identity,identity
  term=terms[C]
  if term[0]=='R':
   a,b=term[1:];assert b==s
   return R(a,t),call('rAtomSecondForward',s,t,a),call('rAtomSecondReverse',s,t,a)
  assert term[0]=='I'
  L,Rr=term[1:];LL,lf,lr=transport(L);RR,rf,rr=transport(Rr)
  fw=mp(mp(call('conditionalImplicationForward',e,L,LL,Rr,RR),lr),rf)
  rv=mp(mp(call('conditionalImplicationReverse',e,L,LL,Rr,RR),lf),rr)
  return I(LL,RR),fw,rv
 @lru_cache(None)
 def vac(C,k):
  if C==F:return call('falsityVacuity',k)
  term=terms[C]
  if term[0]=='R':return call('primitiveMembershipVacuity',term[1],term[2],k)
  assert term[0]=='I'
  L,Rr=term[1:]
  return mp(mp(call('implicationVacuityQuantifiedAntecedent',k,L,Rr),gen(k,vac(L,k))),vac(Rr,k))
 B,fw,rv=transport(A)
 exch=mp(call('exchange',e,A,B),fw)
 ui=mp(mp(call('nativeSpecializationQuantifiedInputs',s,t,A,B),gen(s,exch)),gen(s,vac(B,s)))
 assert nodes[ui][2]==I(Q(s,A),B)
 alpha=mp(mp(call('nativeAlphaLiftQuantifiedInputs',s,t,A,B),gen(s,vac(A,t))),gen(t,ui))
 assert nodes[alpha][2]==I(Q(s,A),Q(t,B))
 return B,alpha
new=[]
a,c,s,t=[T('VAR','ComplementAlignment',name) for name in ('a','c','s','t')]
Cs=AND(I(N(R(a,s)),R(c,s)),I(R(c,s),N(R(a,s))))
Ct=AND(I(N(R(a,t)),R(c,t)),I(R(c,t),N(R(a,t))))
B,p=align(Cs,s,t);assert B==Ct
ne=[[s,a],[s,c],[t,a],[t,c],[s,t]]
new.append(export('complementBinderAlignment',(a,c,s,t),p,diseq=ne))
reverse=call('complementBinderAlignment',a,c,t,s)
assert nodes[reverse][2]==I(Q(t,Ct),Q(s,Cs))
new.append(export('complementBinderAlignmentReverse',(a,c,s,t),reverse,diseq=ne))
d,x,s,t=[T('VAR','DomainAlignment',name) for name in ('d','x','s','t')]
Ds=I(R(d,s),R(x,s));Dt=I(R(d,t),R(x,t))
B,p=align(Ds,s,t);assert B==Dt
ne=[[s,d],[s,x],[t,d],[t,x],[s,t]]
new.append(export('domainBinderAlignment',(d,x,s,t),p,diseq=ne))
reverse=call('domainBinderAlignment',d,x,t,s)
assert nodes[reverse][2]==I(Q(t,Dt),Q(s,Ds))
new.append(export('domainBinderAlignmentReverse',(d,x,s,t),reverse,diseq=ne))
c=dict(base);c.update(format='native-complement-domain-binder-alignment-v1',templates=base['templates']+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN)
pout=H/'native-complement-domain-binder-alignment-certificate.json';assert not pout.exists()
raw=(json.dumps(c,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;pout.write_bytes(raw)
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];proved,sizes,depths,counts=replay(c)
negative=[]
for mode in ('capture_target','capture_source','same_binder','wrong_ui_generalization','wrong_replacement'):
 bad=copy.deepcopy(c);ss=bad['templates'][-4]
 if mode=='capture_target':ss['disequalities']=ss['disequalities'][:2]+ss['disequalities'][3:]
 elif mode=='capture_source':ss['disequalities']=ss['disequalities'][1:]
 elif mode=='same_binder':ss['disequalities']=ss['disequalities'][:-1]
 elif mode=='wrong_ui_generalization':next(r for r in ss['proof'] if r['rule']=='GEN')['args'][0]=a
 else:ss['output']=Q(ss['parameters'][3],F)
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in new},
 'negative_controls':negative,'scope':'Specific complement/domain alpha conversions with explicit capture guards; no general alpha oracle or existential assembly.'}
pout=H/'native-complement-domain-binder-alignment-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
