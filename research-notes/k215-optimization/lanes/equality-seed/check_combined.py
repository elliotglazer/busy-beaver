"""Recheck equality removal against the actual safe-negative K bundle.
The private label is code(not P), the effective positive matrix remains P.
"""
import importlib.util,inspect,json,hashlib
from pathlib import Path
BASE=Path(__file__).parent

def load(name,path):
    s=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
rv=load('reverse_combination',BASE/'check_reverse.py')
cv=load('conversion_combination',BASE/'check_safe_conversion.py')
u=rv.u;c=rv.c
cv.u=u;cv.c=c
I,Q,R,E,N,Ex=c.I,c.Q,c.R,c.E,c.N,c.Ex
old_ax=u.ax_formula

def safe_nks(a,b,m):return Q(m,I(cv.sc(a,b,m,m),N(cv.sr(b,m,m))))
def safe_bundle(a,b,m):
    return N(I(I(E(a,b),Q(m,E(a,b))),I(I(R(a,b),Q(m,R(a,b))),safe_nks(a,b,m))))
def more_ax(name,args):
    if name=='SafeSeed':return safe_bundle(*args)
    return old_ax(name,args)
u.ax_formula=more_ax

def safe_atomic(which,x,y,i):
    delta=I(E(x,y),Q(i,E(x,y)));vrel=I(R(x,y),Q(i,R(x,y)))
    j=safe_nks(x,y,i);gate=u.ax('SafeSeed',x,y,i)
    target=delta if which=='E' else vrel
    nt=u.hyp(N(target))
    if which=='E':
        hd=u.hyp(delta);tail=u.mp(u.efq(I(vrel,j)),u.mp(nt,hd));arrow=u.ded(hd,tail)
    else:
        hv=u.hyp(vrel);tail=u.mp(u.efq(j),u.mp(nt,hv));vj=u.ded(hv,tail)
        arrow=u.mp(u.ax('K',I(vrel,j),delta),vj)
    return u.mp(u.ax('DNE',target),u.ded(nt,u.mp(gate,arrow)))
rv.atomic_vacuity=safe_atomic
rv.vmemo.clear()


def positive_core(a,b,k,m):
    assert k==N(m)
    sj=safe_nks(a,b,k)
    hj=u.hyp(sj)
    delta=I(E(a,b),Q(k,E(a,b)));vrel=I(R(a,b),Q(k,R(a,b)))
    vj=u.mp(u.ax('K',sj,vrel),hj)
    dvj=u.mp(u.ax('K',I(vrel,sj),delta),vj)
    nsj=u.ded(hj,u.mp(u.ax('SafeSeed',a,b,k),dvj))
    first=cv.seed_conversion(a,b,k,k)[1] # safe(k) -> old(not k), same k binder
    hm=u.hyp(m);nm=u.hyp(N(m));double=u.ded(hm,u.ded(nm,u.mp(nm,hm)))
    second=cv.seed_matrix(a,b,k,(u.ax('DNE',m),double))[0]
    out=u.mp(c.compose(first,second),nsj)
    assert u.form(out)==cv.old_seed(a,b,k,m)
    return out


def diamond(b,m):
    k=N(m);req=u.req(b,k,m);cl=u.clos(b,b,k,m)
    j=Q(k,I(cl,N(req)));x=N(Q(b,I(m,N(R(b,k)))));ep=Ex(b,m);rr=Q(b,I(m,ep))
    nm=u.hyp(N(m));hm=u.hyp(m)
    inner=u.ded(nm,u.ded(hm,u.mp(u.efq(N(R(b,k))),u.mp(nm,hm))))
    xep=c.contrapose(u.normal(b,inner));req_rr=u.normal(b,c.under_antecedent(m,xep))
    mv=rv.vac(k,m)
    rr_vac=c.allvac(k,b,I(m,ep),c.impvac(k,m,ep,mv,c.exvac(k,b,m,mv)))
    nj=positive_core(b,b,k,m)
    nr=u.hyp(N(rr));nreq=u.mp(c.contrapose(req_rr),nr)
    cl_nr=u.mp(u.ax('K',N(req),cl),nreq)
    to_cl_nr=u.ded(nr,cl_nr)
    to_j=c.compose(c.negvac(k,rr,rr_vac),u.normal(k,to_cl_nr))
    nr2=u.hyp(N(rr));nnrr=u.ded(nr2,u.mp(nj,u.mp(to_j,nr2)))
    rrproof=u.mp(u.ax('DNE',rr),nnrr)
    return c.closed_unbox(b,rrproof)

def unboxed(i,f):return c.t_from_negative_diamond(i,f,diamond(i,N(f)))

# Reuse the reviewed reverse argument with precisely two mathematical changes:
# private = not(matrix), and its positive seed core comes from safe conversion.
source=inspect.getsource(rv.reverse)
source=source.replace('def reverse(kind,a,b,d):','def combined_reverse(kind,a,b,d):')
source=source.replace('private=mat;', 'private=N(mat);')
source=source.replace('j=u.nks(h,b,private)', 'j=Q(private,I(cl,N(req)))')
old_block="""    hj=u.hyp(j)
    delta=I(E(h,b),Q(private,E(h,b)));vrel=I(R(h,b),Q(private,R(h,b)))
    vj=u.mp(u.ax('K',j,vrel),hj)
    dvj=u.mp(u.ax('K',I(vrel,j),delta),vj)
    nj=u.ded(hj,u.mp(u.ax('KSeed',h,b,private),dvj))"""
assert old_block in source
source=source.replace(old_block,'    nj=positive_core(h,b,private,mat)')
ns=dict(rv.__dict__);ns.update({'unboxed':unboxed,'positive_core':positive_core})
exec(compile(source,str(BASE/'combined-reverse-in-memory.py'),'exec'),ns)
reverse=ns['combined_reverse']
a,b,d=map(u.P,('a','b','d'))
pf=reverse('first',a,b,d);ps=reverse('second',a,b,d);pd=reverse('diagonal',a,b,d)
he=u.hyp(E(a,b));hbb=u.hyp(R(b,b));haa=u.mp(u.mp(pd,he),hbb)
pc1=u.ded(he,u.ded(hbb,u.mp(u.mp(rv.memright(a,b,a),he),haa)))
he=u.hyp(E(a,b));hbb=u.hyp(R(b,b));haa=u.mp(u.mp(pd,he),hbb)
pc2=u.ded(he,u.ded(hbb,u.mp(u.mp(rv.memleft(a,b,a),he),haa)))
outputs={'reverse_first_generic':pf,'reverse_second_generic':ps,'reverse_diagonal':pd,'reverse_first_d_equals_b':pc1,'reverse_second_d_equals_b':pc2}
goals=rv.goals
# Independent SafeSeed reconstruction, separate from generator definitions.
previous=c.reconstruct

def safe_req(b,k,m):return c.qa(b,c.ia(c.qa(b,c.ia(c.ra(b,k),m)),m))
def safe_clos(a,b,k,m):
    subset=c.qa(k,c.ia(c.ra(k,a),c.ra(k,b)))
    rs=c.qa(a,c.ia(subset,safe_req(b,k,m)))
    return c.qa(b,c.ia(c.ra(b,k),c.na(c.qa(a,c.ia(rs,m)))))
def independently(name,args):
    if name=='SafeSeed':
        a,b,m=args
        j=c.qa(m,c.ia(safe_clos(a,b,m,m),c.na(safe_req(b,m,m))))
        delta=c.ia(c.ea(a,b),c.qa(m,c.ea(a,b)));v=c.ia(c.ra(a,b),c.qa(m,c.ra(a,b)))
        return c.na(c.ia(delta,c.ia(v,j)))
    return previous(name,args)
c.reconstruct=independently
assert u.validate() and c.check(u.nodes,outputs,goals)
negative=dict(goals);negative['reverse_diagonal']=I(E(a,b),I(R(b,b),N(R(a,a))))
try:c.check(u.nodes,outputs,negative)
except AssertionError:altered=True
else:raise AssertionError('altered endpoint accepted')
needed=set()
def visit(k):
    if k in needed:return
    for p in u.nodes[k]['parents']:visit(p)
    needed.add(k)
for n in outputs.values():visit(n)
order=sorted(needed);remap={k:j for j,k in enumerate(order)}
pruned=[]
for k in order:
    node=u.nodes[k];assert not node['open']
    pruned.append({**node,'parents':tuple(remap[x] for x in node['parents']),'open':frozenset()})
po={name:remap[k] for name,k in outputs.items()}
assert c.check(pruned,po,goals)
resources=sorted(set(n['rule'] for n in pruned)-{'mp','gen','hyp'})
assert set(resources)<=set(['K','S','DNE','rho1','rho2','rho3','rho4','rho5','rho6','SafeSeed'])
terms=[];ids={}
def tid(t):
    if t in ids:return ids[t]
    row=list(t) if t[0] in ('zero','parameter') else [t[0],*[tid(x) for x in t[1:]]]
    j=len(terms);terms.append(row);ids[t]=j;return j
nodes=[[n['rule'],tid(n['formula']),list(n['parents']),[tid(x) for x in n['args']]] for n in pruned]
obj={'format':'shared-formula-hilbert-v1','terms':terms,'nodes':nodes,'outputs':po,'goals':{k:tid(v) for k,v in goals.items()}}
raw=json.dumps(obj,separators=(',',':')).encode()+b'\n';assert len(raw)<2_000_000
j=json.loads(raw);ts=[]
for row in j['terms']:
    ts.append(tuple(row) if row[0] in ('zero','parameter') else (row[0],*[ts[x] for x in row[1:]]))
roundtrip=[{'rule':r,'formula':ts[f],'parents':tuple(ps),'args':tuple(ts[x] for x in ar),'open':frozenset()} for r,f,ps,ar in j['nodes']]
assert c.check(roundtrip,j['outputs'],{k:ts[v] for k,v in j['goals'].items()})
(BASE/'combined-certificate.json').write_bytes(raw)
rec={'status':'COMBINED_SAFE_NEGATIVE_EQUALITY_ARGUMENT_CHECKED','nodes':len(nodes),'terms':len(terms),'certificate_bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'resources':resources,'no_old_seed_axioms':True,'no_G':True,'all_generalizations_closed':True,'independent_reconstruction':True,'stored_certificate_replayed':True,'altered_final_rejected':altered,'private_binder':'Every effective positive seed instance uses private label code(not matrix). Its core is derived from the actual safe-negative candidate bundle at that raw negative code.','side_conditions':{'generic':'a!=b and d!=b','diagonal_and_collisions':'a!=b'},'scope':'Candidate-specific finite schematic Hilbert proof of reverse membership. K/S/DNE derived propositional interfaces remain external; full N interpretation and proof-assistant verification are not asserted.'}
(BASE/'combined-result.json').write_text(json.dumps(rec,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:rec[k] for k in ('status','nodes','terms','certificate_bytes','resources','sha256','altered_final_rejected')}))
