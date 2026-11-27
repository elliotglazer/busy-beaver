"""Exact pointwise Hilbert conversion of negative K seed, binder preserved.
No quantifier elimination, idempotence, alpha-renaming, or old seed axiom used.
"""
import importlib.util,json,hashlib
from pathlib import Path
BASE=Path(__file__).parent
s=importlib.util.spec_from_file_location('modal_conversion',BASE/'check_modal.py')
c=importlib.util.module_from_spec(s);s.loader.exec_module(c)
u=c.u; I,Q,R,E,N,Ex=c.I,c.Q,c.R,c.E,c.N,c.Ex

def refl(a):
    x=u.ident(a);return x,x

def flip(p):return p[1],p[0]
def trans(x,y):return c.compose(x[0],y[0]),c.compose(y[1],x[1])
def ne(x):return c.contrapose(x[1]),c.contrapose(x[0])
def qe(i,x):return u.normal(i,x[0]),u.normal(i,x[1])
def ie(x,y):
    _,a,aa=u.form(x[0]);_,b,bb=u.form(y[0])
    def one(a,b,aa,bb,back,forward):
        h=u.hyp(I(a,b)); ha=u.hyp(aa)
        z=u.mp(forward,u.mp(h,u.mp(back,ha)))
        return u.ded(h,u.ded(ha,z))
    return one(a,b,aa,bb,x[1],y[0]),one(aa,bb,a,b,x[0],y[1])

def contraposition_equivalence(p,q):
    old=I(N(p),N(q));new=I(q,p)
    h=u.hyp(old); hq=u.hyp(q); np=u.hyp(N(p))
    f=u.mp(u.mp(h,np),hq)
    pp=u.mp(u.ax('DNE',p),u.ded(np,f))
    forward=u.ded(h,u.ded(hq,pp))
    h=u.hyp(new); np=u.hyp(N(p)); hq=u.hyp(q)
    reverse=u.ded(h,u.ded(np,u.ded(hq,u.mp(np,u.mp(h,hq)))))
    assert u.form(forward)==I(old,new) and u.form(reverse)==I(new,old)
    return forward,reverse

def sr(b,k,m):return Q(b,I(Q(b,I(R(b,k),m)),m))
def sc(a,b,k,m):
    sub=Q(k,I(R(k,a),R(k,b)))
    rr=Q(a,I(sub,sr(b,k,m)))
    return Q(b,I(R(b,k),N(Q(a,I(rr,m)))))
def old_seed(a,b,k,m):return N(Q(k,I(u.clos(a,b,k,m),N(u.req(b,k,m)))))
def safe_seed(a,b,k,m):return N(Q(k,I(sc(a,b,k,m),N(sr(b,k,m)))))

def req_conversion(b,k,m):
    atom=R(b,k)
    inner=contraposition_equivalence(m,atom)
    first=qe(b,ie(refl(N(m)),ne(qe(b,inner))))
    second=qe(b,contraposition_equivalence(m,Q(b,I(atom,m))))
    out=trans(first,second)
    assert u.form(out[0])==I(u.req(b,k,N(m)),sr(b,k,m))
    return out

def clos_conversion(a,b,k,m):
    sub=Q(k,I(R(k,a),R(k,b)))
    reqeq=req_conversion(b,k,m)
    first=qe(b,ie(refl(R(b,k)),ne(qe(a,ie(refl(N(m)),ne(qe(a,ie(refl(sub),reqeq))))))))
    inner=contraposition_equivalence(m,Q(a,I(sub,sr(b,k,m))))
    second=qe(b,ie(refl(R(b,k)),ne(qe(a,inner))))
    out=trans(first,second)
    assert u.form(out[0])==I(u.clos(a,b,k,N(m)),sc(a,b,k,m))
    return out

def seed_conversion(a,b,k,m):
    out=ne(qe(k,ie(clos_conversion(a,b,k,m),ne(req_conversion(b,k,m)))))
    assert u.form(out[0])==I(old_seed(a,b,k,N(m)),safe_seed(a,b,k,m))
    return out

def req_matrix(a,b,k,eq):
    inner=ie(eq,refl(N(R(b,k))))
    return qe(b,ie(eq,ne(qe(b,inner))))

def clos_matrix(a,b,k,eq):
    sub=Q(k,I(R(k,a),R(k,b)))
    inner=qe(a,ie(refl(sub),req_matrix(a,b,k,eq)))
    middle=qe(a,ie(eq,ne(inner)))
    return qe(b,ie(refl(R(b,k)),ne(middle)))

def seed_matrix(a,b,k,eq):
    return ne(qe(k,ie(clos_matrix(a,b,k,eq),ne(req_matrix(a,b,k,eq)))))

a,b,k,m,p=map(u.P,('a','b','k','m','P'))
r=req_conversion(b,k,m);cl=clos_conversion(a,b,k,m);ss=seed_conversion(a,b,k,m)
raw=N(p)
same_binder=seed_conversion(a,b,raw,raw)
hp=u.hyp(p);np=u.hyp(N(p));double=u.ded(hp,u.ded(np,u.mp(np,hp)))
dne_equiv=(u.ax('DNE',p),double)
to_positive=seed_matrix(a,b,raw,dne_equiv)
combined=trans(flip(same_binder),to_positive)
assert u.form(combined[0])==I(safe_seed(a,b,raw,raw),old_seed(a,b,raw,p))
outputs={
 'request_old_negative_to_safe':r[0],'request_safe_to_old_negative':r[1],
 'closure_old_negative_to_safe':cl[0],'closure_safe_to_old_negative':cl[1],
 'seed_old_negative_to_safe':ss[0],'seed_safe_to_old_negative':ss[1],
 'safe_raw_not_P_to_old_P_same_private':combined[0],
 'old_P_to_safe_raw_not_P_same_private':combined[1]}
goals={name:u.form(node) for name,node in outputs.items()}
assert u.validate() and c.check(u.nodes,outputs,goals)
negative=dict(goals);negative['safe_raw_not_P_to_old_P_same_private']=I(safe_seed(a,b,raw,raw),N(old_seed(a,b,raw,p)))
try:c.check(u.nodes,outputs,negative)
except AssertionError:altered=True
else:raise AssertionError('wrong endpoint accepted')
needed=set()
def visit(n):
    if n in needed:return
    for q in u.nodes[n]['parents']:visit(q)
    needed.add(n)
for n in outputs.values():visit(n)
order=sorted(needed);remap={k:i for i,k in enumerate(order)}
pruned=[]
for n in order:
    old=u.nodes[n];assert not old['open']
    pruned.append({**old,'parents':tuple(remap[x] for x in old['parents']),'open':frozenset()})
po={k:remap[v] for k,v in outputs.items()}
assert c.check(pruned,po,goals)
terms=[];ids={}
def tid(t):
    if t in ids:return ids[t]
    row=list(t) if t[0] in ('zero','parameter') else [t[0],*[tid(x) for x in t[1:]]]
    j=len(terms);terms.append(row);ids[t]=j;return j
ns=[[n['rule'],tid(n['formula']),list(n['parents']),[tid(x) for x in n['args']]] for n in pruned]
obj={'format':'shared-formula-hilbert-v1','terms':terms,'nodes':ns,'outputs':po,'goals':{k:tid(v) for k,v in goals.items()}}
rawcert=json.dumps(obj,separators=(',',':')).encode()+b'\n';assert len(rawcert)<2_000_000
j=json.loads(rawcert);ts=[]
for row in j['terms']:
    ts.append(tuple(row) if row[0] in ('zero','parameter') else (row[0],*[ts[x] for x in row[1:]]))
roundtrip=[{'rule':r,'formula':ts[f],'parents':tuple(ps),'args':tuple(ts[x] for x in ar),'open':frozenset()} for r,f,ps,ar in j['nodes']]
assert c.check(roundtrip,j['outputs'],{k:ts[v] for k,v in j['goals'].items()})
(BASE/'safe-conversion-certificate.json').write_bytes(rawcert)
resources=sorted(set(n['rule'] for n in pruned)-{'mp','gen','hyp'})
assert set(resources)<=set(['K','S','DNE','rho2'])
rec={'status':'POINTWISE_SAFE_NEGATIVE_SEED_CONVERSION_CHECKED','nodes':len(ns),'terms':len(terms),'certificate_bytes':len(rawcert),'sha256':hashlib.sha256(rawcert).hexdigest(),'resources':resources,'all_generalizations_closed':True,'independent_reconstruction':True,'stored_certificate_replayed':True,'altered_final_rejected':altered,'outputs':{name:{'node':po[name],'formula':goals[name]} for name in outputs},'private_binder':'The final conversion has private binder code(not P) on BOTH sides; no alpha-renaming occurs.','scope':'Propositional and normal-modal conversion only. No seed axiom, universal elimination, equality principle, or quantifier idempotence is used. K/S/DNE are the unchanged calibrated propositional interfaces.'}
(BASE/'safe-conversion-result.json').write_text(json.dumps(rec,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:rec[k] for k in ('status','nodes','terms','certificate_bytes','resources','sha256','altered_final_rejected')}))

