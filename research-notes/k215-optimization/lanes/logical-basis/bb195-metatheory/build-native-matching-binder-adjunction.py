"""Finite matching-binder complement/CADJ composition and AS-domain closure."""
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
def right(p):return dne(neg_imp_right(p))
def intro(p,q):
 h=hyp(I(nodes[p][2],N(nodes[q][2])))
 return abstract(h,mp(mp(h,p),q))
def iff(p,q):return AND(I(p,q),I(q,p))
def nb(a,b,v):return AND(Q(v,iff(R(a,v),R(b,v))),Q(v,iff(R(v,a),R(v,b))))
P,Trow,Rrow,B=[T('VAR','ComplementCADJBoolean',name) for name in ('P','T','R','B')]
C=AND(I(N(P),Trow),I(Trow,N(P)))
D=AND(I(I(Trow,B),Rrow),I(Rrow,I(Trow,B)))
A=AND(I(I(N(P),B),Rrow),I(Rrow,I(N(P),B)))
hc=hyp(C);hd=hyp(D)
np_t=neg_imp_left(hc);t_np=right(hc);q_r=neg_imp_left(hd);r_q=right(hd)
hq=hyp(I(N(P),B));ht=hyp(Trow)
t_b=abstract(ht,mp(hq,mp(t_np,ht)))
forward=abstract(hq,mp(q_r,t_b))
hr=hyp(Rrow);hnp=hyp(N(P))
reverse=abstract(hr,abstract(hnp,mp(mp(r_q,hr),mp(np_t,hnp))))
point=abstract(hc,abstract(hd,intro(forward,reverse)))
assert nodes[point][2]==I(C,I(D,A))
new=[export('complementCadjBooleanComposition',(P,Trow,Rrow,B),point)]
a,b,c,z,u,v=[T('VAR','MatchingAdjunction',name) for name in ('a','b','c','z','u','v')]
p=R(a,u);t=R(c,u);r=R(z,u);n=nb(u,b,v)
comp=AND(I(N(p),t),I(t,N(p)))
cadj=AND(I(I(t,n),r),I(r,I(t,n)))
adj=AND(I(I(N(p),n),r),I(r,I(N(p),n)))
hc=hyp(Q(u,comp));hd=hyp(Q(u,cadj))
body=gen(u,call('complementCadjBooleanComposition',p,t,r,n))
qa=forall_mp(u,hd,forall_mp(u,hc,body))
matched=abstract(hc,abstract(hd,qa))
assert nodes[matched][2]==I(Q(u,comp),I(Q(u,cadj),Q(u,adj)))
new.append(export('matchingBinderAdjunction',(a,b,c,z,u,v),matched))
# Generic pointwise preservation of the original row in an adjunction row.
P,Rrow,B=[T('VAR','AdjunctionInclusion',name) for name in ('P','R','B')]
Ad=AND(I(I(N(P),B),Rrow),I(Rrow,I(N(P),B)))
ha=hyp(Ad);hp=hyp(P);hnp=hyp(N(P))
np_b=abstract(hnp,explode(mp(hnp,hp),B))
incl=abstract(ha,abstract(hp,mp(neg_imp_left(ha),np_b)))
assert nodes[incl][2]==I(Ad,I(P,Rrow))
new.append(export('adjunctionIncludesOriginalRow',(P,Rrow,B),incl))
# Domain D_d(x) uses the SAME displayed binder u here. No binder change is hidden.
d,x,b,z,u,v=[T('VAR','AdjunctionDomainClosure',name) for name in ('d','x','b','z','u','v')]
p=R(x,u);r=R(z,u);basep=R(d,u);n=nb(u,b,v)
Ad=AND(I(I(N(p),n),r),I(r,I(N(p),n)))
Dx=Q(u,I(basep,p));Dz=Q(u,I(basep,r));AQ=Q(u,Ad)
ha=hyp(AQ);hd=hyp(Dx)
p_r=forall_mp(u,ha,gen(u,call('adjunctionIncludesOriginalRow',p,r,n)))
compq=gen(u,call('composition',basep,p,r))
out=forall_mp(u,p_r,forall_mp(u,hd,compq))
closure=abstract(ha,abstract(hd,out))
assert nodes[closure][2]==I(AQ,I(Dx,Dz))
new.append(export('matchingBinderAdjunctionDomainClosure',(d,x,b,z,u,v),closure))
c=dict(base);c.update(format='native-matching-binder-adjunction-v1',templates=base['templates']+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN)
pout=H/'native-matching-binder-adjunction-certificate.json';assert not pout.exists()
raw=(json.dumps(c,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;pout.write_bytes(raw)
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];proved,sizes,depths,counts=replay(c)
negative=[]
for mode in ('drop_complement_premise','drop_domain_premise','wrong_gen','reverse_inclusion'):
 bad=copy.deepcopy(c)
 if mode=='drop_complement_premise':bad['templates'][-3]['output']=terms[bad['templates'][-3]['output']][2]
 elif mode=='drop_domain_premise':bad['templates'][-1]['output']=I(AQ,Dz)
 elif mode=='wrong_gen':next(r for r in bad['templates'][-1]['proof'] if r['rule']=='GEN')['args'][0]=z
 else:
  s=bad['templates'][-2];pp,rr,bb=s['parameters'];ad=AND(I(I(N(pp),bb),rr),I(rr,I(N(pp),bb)));s['output']=I(ad,I(rr,pp))
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in new},
 'negative_controls':negative,'scope':'Only exact same-binder row composition and D-domain closure; actual binder alignment and existential witnesses remain separate.'}
pout=H/'native-matching-binder-adjunction-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
