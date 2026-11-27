"""Checked schematic reverse membership proof for the equality-vacuity K seed.
Uses explicit atomic vacuity guards, original rho1 orientation, and a constructed
modal T proof. No primitive equality reflexivity, symmetry, or G is allowed.
"""
import importlib.util,json,hashlib
from pathlib import Path
BASE=Path(__file__).parent
s=importlib.util.spec_from_file_location('modal',BASE/'check_modal.py')
c=importlib.util.module_from_spec(s);s.loader.exec_module(c)
u=c.u
I,Q,R,E,N,Ex=c.I,c.Q,c.R,c.E,c.N,c.Ex
old_ax=u.ax_formula

def And(a,b):return N(I(a,N(b)))
def seed(a,b,m):
    return N(I(I(E(a,b),Q(m,E(a,b))),I(I(R(a,b),Q(m,R(a,b))),u.nks(a,b,m))))

def more_ax(name,ar):
    if name=='rho3':
        a,b,d=ar;return I(E(a,b),I(R(d,a),R(d,b)))
    if name=='rho5':
        a,b,d=ar;return I(E(d,a),I(R(d,b),R(a,b)))
    if name=='EqVac':
        a,b,i=ar;return I(E(a,b),Q(i,E(a,b)))
    if name=='RelVac':
        a,b,i=ar;return I(R(a,b),Q(i,R(a,b)))
    if name=='KSeed':
        a,b,m=ar;return seed(a,b,m)
    return old_ax(name,ar)
u.ax_formula=more_ax

def atomic_vacuity(which,x,y,i):
    delta=I(E(x,y),Q(i,E(x,y)))
    vrel=I(R(x,y),Q(i,R(x,y)))
    j=u.nks(x,y,i)
    gate=u.ax('KSeed',x,y,i)
    target=delta if which=='E' else vrel
    nt=u.hyp(N(target))
    if which=='E':
        hd=u.hyp(delta)
        tail=u.mp(u.efq(I(vrel,j)),u.mp(nt,hd))
        arrow=u.ded(hd,tail)
    else:
        hv=u.hyp(vrel)
        tail=u.mp(u.efq(j),u.mp(nt,hv))
        vj=u.ded(hv,tail)
        arrow=u.mp(u.ax('K',I(vrel,j),delta),vj)
    nnt=u.ded(nt,u.mp(gate,arrow))
    return u.mp(u.ax('DNE',target),nnt)

vmemo={}
def vac(i,f):
    key=i,f
    if key in vmemo:return vmemo[key]
    if f==u.F:p=u.efq(Q(i,f))
    elif f[0]=='R':p=atomic_vacuity('R',f[1],f[2],i)
    elif f[0]=='E':p=atomic_vacuity('E',f[1],f[2],i)
    elif f[0]=='I':p=c.impvac(i,f[1],f[2],vac(i,f[1]),vac(i,f[2]))
    elif f[0]=='Q':p=c.allvac(i,f[1],f[2],vac(i,f[2]))
    else:raise AssertionError('Unsupported fresh formula '+repr(f))
    assert u.form(p)==I(f,Q(i,f))
    vmemo[key]=p;return p

def and_intro(a,b):
    x,y=u.form(a),u.form(b);h=u.hyp(I(x,N(y)))
    return u.ded(h,u.mp(u.mp(h,a),b))

def and_left(x,y):
    h=u.hyp(And(x,y)); nx=u.hyp(N(x)); hx=u.hyp(x)
    xny=u.ded(hx,u.mp(u.efq(N(y)),u.mp(nx,hx)))
    nnx=u.ded(nx,u.mp(h,xny))
    return u.ded(h,u.mp(u.ax('DNE',x),nnx))

def and_right(x,y):
    h=u.hyp(And(x,y)); ny=u.hyp(N(y))
    xny=u.mp(u.ax('K',N(y),x),ny)
    nny=u.ded(ny,u.mp(h,xny))
    return u.ded(h,u.mp(u.ax('DNE',y),nny))

def exists_dist(i,a,b):
    hab=u.hyp(I(a,b)); nb=u.hyp(N(b)); ha=u.hyp(a)
    cp=u.ded(hab,u.ded(nb,u.ded(ha,u.mp(nb,u.mp(hab,ha)))))
    cpq=u.normal(i,cp)
    hq=u.hyp(Q(i,I(a,b))); hea=u.hyp(Ex(i,a)); hqnb=u.hyp(Q(i,N(b)))
    qnba=u.mp(cpq,hq)
    qna=u.mp(u.mp(u.ax('rho2',i,N(b),N(a)),qnba),hqnb)
    eb=u.ded(hqnb,u.mp(hea,qna))
    return u.ded(hq,u.ded(hea,eb))

def exists_vacuous(i,a,va):
    na=u.hyp(N(a)); ea=u.hyp(Ex(i,a))
    qna=u.mp(c.negvac(i,a,va),na)
    nna=u.ded(na,u.mp(ea,qna))
    return u.ded(ea,u.mp(u.ax('DNE',a),nna))

def raw_exists_elim(i,a,b,target,direct,vt):
    # direct is a -> (b -> target).
    assert u.form(direct)==I(a,I(b,target))
    nt=u.hyp(N(target)); ha=u.hyp(a); hb=u.hyp(b)
    v=u.mp(nt,u.mp(u.mp(direct,ha),hb))
    point=u.ded(nt,u.ded(ha,u.ded(hb,v)))
    norm=u.normal(i,point)
    raw=N(Q(i,I(a,N(b)))); hr=u.hyp(raw); hnt=u.hyp(N(target))
    qnt=u.mp(c.negvac(i,target,vt),hnt)
    qbody=u.mp(norm,qnt)
    nnt=u.ded(hnt,u.mp(hr,qbody))
    return u.ded(hr,u.mp(u.ax('DNE',target),nnt))

def memleft(x,y,z):return u.ax('rho5',y,z,x)
def memright(x,y,z):return u.ax('rho3',x,y,z)
def chi(kind,d,t):
    if kind=='first':return R(t,d)
    if kind=='second':return R(d,t)
    assert kind=='diagonal';return R(t,t)

def direct_chi(kind,d,x,y):
    if kind=='first':return memleft(x,y,d)
    if kind=='second':return memright(x,y,d)
    he=u.hyp(E(x,y)); hm=u.hyp(R(x,x))
    yx=u.mp(u.mp(memleft(x,y,x),he),hm)
    yy=u.mp(u.mp(memright(x,y,y),he),yx)
    return u.ded(he,u.ded(hm,yy))

def unboxed(i,f):
    nm=N(f)
    return c.t_from_negative_diamond(i,f,c.diamond(i,nm,vac(nm,nm)))


def reverse(kind,a,b,d):
    pa,q=chi(kind,d,a),chi(kind,d,b)
    mat=And(E(b,a),N(q)); private=mat; h=('succ',private)
    ma,mb=R(a,private),R(b,private)
    target=I(E(a,b),I(q,pa))
    req=u.req(b,private,mat);cl=u.clos(h,b,private,mat);j=u.nks(h,b,private)
    # not pa -> exists_b mat, with generalization guarded by vacuity of not pa.
    hnp=u.hyp(N(pa)); heba=u.hyp(E(b,a)); hq=u.hyp(q)
    gotpa=u.mp(u.mp(direct_chi(kind,d,b,a),heba),hq)
    nq=u.ded(hq,u.mp(hnp,gotpa))
    matproof=and_intro(heba,nq)
    point=u.ded(hnp,u.ded(heba,matproof))
    qpoint=c.compose(vac(b,N(pa)),u.normal(b,point))
    np=u.hyp(N(pa)); qbpoint=u.mp(qpoint,np)
    em=u.mp(u.mp(exists_dist(b,E(b,a),mat),qbpoint),u.ax('rho1',b,a))
    initial=u.ded(np,em)
    # Raw request witness -> M(a,private), with no existential-idempotence rule.
    hp=u.hyp(mat); hm=u.hyp(mb)
    eq=u.mp(and_left(E(b,a),N(q)),hp)
    gotma=u.mp(u.mp(memleft(b,a,private),eq),hm)
    direct=u.ded(hp,u.ded(hm,gotma))
    rawto=raw_exists_elim(b,mat,mb,ma,direct,vac(b,ma))
    req_to_q=u.normal(b,c.under_antecedent(mat,rawto))
    # Closure range projection. The inner h-bound residual can be discarded.
    sub=Q(private,I(R(private,h),R(private,b)))
    residual=Q(h,I(sub,req))
    rawh=N(Q(h,I(mat,N(residual))))
    assert cl==Q(b,I(mb,rawh))
    rawh_to=raw_exists_elim(h,mat,residual,mat,u.ax('K',mat,residual),vac(h,mat))
    range_all=u.normal(b,c.under_antecedent(mb,rawh_to))
    range_at=c.compose(range_all,unboxed(b,I(mb,mat)))
    # Under closure and request, reverse rewriting follows classically.
    hc=u.hyp(cl); hr=u.hyp(req); he=u.hyp(E(a,b)); hqq=u.hyp(q); hnpa=u.hyp(N(pa))
    emp=u.mp(initial,hnpa)
    qpm=u.mp(req_to_q,hr)
    exma=u.mp(u.mp(exists_dist(b,mat,ma),qpm),emp)
    mapa=u.mp(exists_vacuous(b,ma,vac(b,ma)),exma)
    mbpb=u.mp(u.mp(memleft(a,b,private),he),mapa)
    matb=u.mp(u.mp(range_at,hc),mbpb)
    notq=u.mp(and_right(E(b,a),N(q)),matb)
    nnpa=u.ded(hnpa,u.mp(notq,hqq))
    paout=u.mp(u.ax('DNE',pa),nnpa)
    r_under=u.ded(he,u.ded(hqq,paout))
    cl_req_r=u.ded(hc,u.ded(hr,r_under))
    assert u.form(cl_req_r)==I(cl,I(req,target))
    # Eliminate the private container directly against not nks.
    nr=u.hyp(N(target)); hcc=u.hyp(cl); hrr=u.hyp(req)
    rt=u.mp(u.mp(cl_req_r,hcc),hrr)
    nr_cl_nrq=u.ded(nr,u.ded(hcc,u.ded(hrr,u.mp(nr,rt))))
    to_j=c.compose(c.negvac(private,target,vac(private,target)),u.normal(private,nr_cl_nrq))
    assert u.form(to_j)==I(N(target),j)
    hj=u.hyp(j)
    delta=I(E(h,b),Q(private,E(h,b)));vrel=I(R(h,b),Q(private,R(h,b)))
    vj=u.mp(u.ax('K',j,vrel),hj)
    dvj=u.mp(u.ax('K',I(vrel,j),delta),vj)
    nj=u.ded(hj,u.mp(u.ax('KSeed',h,b,private),dvj))
    hnrt=u.hyp(N(target))
    nnrt=u.ded(hnrt,u.mp(nj,u.mp(to_j,hnrt)))
    out=u.mp(u.ax('DNE',target),nnrt)
    assert u.form(out)==target and not u.nodes[out]['open']
    return out


a,b,d=map(u.P,('a','b','d'))
pf=reverse('first',a,b,d); ps=reverse('second',a,b,d); pd=reverse('diagonal',a,b,d)
he=u.hyp(E(a,b)); hbb=u.hyp(R(b,b))
haa=u.mp(u.mp(pd,he),hbb)
first_collision=u.ded(he,u.ded(hbb,u.mp(u.mp(memright(a,b,a),he),haa)))
he=u.hyp(E(a,b)); hbb=u.hyp(R(b,b))
haa=u.mp(u.mp(pd,he),hbb)
second_collision=u.ded(he,u.ded(hbb,u.mp(u.mp(memleft(a,b,a),he),haa)))
outputs={'reverse_first_generic':pf,'reverse_second_generic':ps,'reverse_diagonal':pd,'reverse_first_d_equals_b':first_collision,'reverse_second_d_equals_b':second_collision}
goals={
 'reverse_first_generic':I(E(a,b),I(R(b,d),R(a,d))),
 'reverse_second_generic':I(E(a,b),I(R(d,b),R(d,a))),
 'reverse_diagonal':I(E(a,b),I(R(b,b),R(a,a))),
 'reverse_first_d_equals_b':I(E(a,b),I(R(b,b),R(a,b))),
 'reverse_second_d_equals_b':I(E(a,b),I(R(b,b),R(b,a)))}
assert u.validate()
# Independent reconstruction extends the modal checker's independent grammar.
old_reconstruct=c.reconstruct

def independent(name,ar):
    if name=='rho3':
        a,b,d=ar;return c.ia(c.ea(a,b),c.ia(c.ra(d,a),c.ra(d,b)))
    if name=='rho5':
        a,b,d=ar;return c.ia(c.ea(d,a),c.ia(c.ra(d,b),c.ra(a,b)))
    if name=='EqVac':
        a,b,i=ar;return c.ia(c.ea(a,b),c.qa(i,c.ea(a,b)))
    if name=='RelVac':
        a,b,i=ar;return c.ia(c.ra(a,b),c.qa(i,c.ra(a,b)))
    if name=='KSeed':
        a,b,m=ar
        j=c.qa(m,c.ia(c.closa(a,b,m,m),c.na(c.reqa(b,m,m))))
        delta=c.ia(c.ea(a,b),c.qa(m,c.ea(a,b)))
        vrel=c.ia(c.ra(a,b),c.qa(m,c.ra(a,b)))
        return c.na(c.ia(delta,c.ia(vrel,j)))
    return old_reconstruct(name,ar)
c.reconstruct=independent
assert c.check(u.nodes,outputs,goals)
negative=dict(goals);negative['reverse_diagonal']=I(E(a,b),I(R(b,b),N(R(a,a))))
try:c.check(u.nodes,outputs,negative)
except AssertionError:altered=True
else:raise AssertionError('altered endpoint accepted')
needed=set()
def visit(k):
    if k in needed:return
    for p in u.nodes[k]['parents']:visit(p)
    needed.add(k)
for k in outputs.values():visit(k)
order=sorted(needed);remap={k:j for j,k in enumerate(order)}
pruned=[]
for k in order:
    n=u.nodes[k];assert not n['open']
    pruned.append({**n,'parents':tuple(remap[p] for p in n['parents']),'open':frozenset()})
po={k:remap[v] for k,v in outputs.items()}
assert c.check(pruned,po,goals)
terms=[];termids={}
def tid(t):
    if t in termids:return termids[t]
    if t[0] in ('zero','parameter'):row=list(t)
    else:row=[t[0],*[tid(x) for x in t[1:]]]
    k=len(terms);terms.append(row);termids[t]=k;return k
nodes=[]
for n in pruned:nodes.append([n['rule'],tid(n['formula']),list(n['parents']),[tid(x) for x in n['args']]])
obj={'format':'shared-formula-hilbert-v1','terms':terms,'nodes':nodes,'outputs':po,'goals':{k:tid(v) for k,v in goals.items()}}
raw=json.dumps(obj,separators=(',',':')).encode()+b'\n'
assert len(raw)<2_000_000
# Round-trip the stored representation through the independent checker.
j=json.loads(raw);ts=[]
for row in j['terms']:
    if row[0] in ('zero','parameter'):ts.append(tuple(row))
    else:ts.append((row[0],*[ts[x] for x in row[1:]]))
ns=[{'rule':r,'formula':ts[f],'parents':tuple(ps),'args':tuple(ts[x] for x in ar),'open':frozenset()} for r,f,ps,ar in j['nodes']]
assert c.check(ns,j['outputs'],{k:ts[v] for k,v in j['goals'].items()})
(BASE/'reverse-certificate.json').write_bytes(raw)
resources=sorted(set(n['rule'] for n in pruned)-{'hyp','mp','gen'})
rec={'status':'SCHEMATIC_HILBERT_REVERSE_ARGUMENT_CHECKED','nodes':len(nodes),'formula_terms':len(terms),'certificate_bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'resources':resources,'no_G':True,'no_primitive_equality_symmetry':True,'matrix_vacuity_derived_from_atomic_vacuity': 'MatrixVac' not in resources,'all_generalizations_closed':True,'independent_reconstruction':True,'stored_certificate_replayed':True,'altered_final_rejected':altered,'outputs':{k:{'node':po[k],'formula':goals[k]} for k in outputs},'side_conditions':{'generic':'a!=b and d!=b','diagonal':'a!=b','d_equals_b':'a!=b; derived from diagonal plus direct rewriting','a_equals_b':'propositional identity; not part of this certificate'},'freshness_status':'Guard obligations for each atomic vacuity and seed instance are exported below, not yet independently proven numerically. For each reverse proof c=code(E(b,a) AND not chi(b)); h=c+1. Each derived modal T instance uses matrix not(M(b,c)->P), whose code exceeds b.','guards':[{'kind':n['rule'],'arguments':n['args']} for n in pruned if n['rule'] in ('EqVac','RelVac','Seed','KSeed')],'scope':'Finite schematic Hilbert DAG relative to K/S/DNE interfaces and explicitly guarded atomic-vacuity/seed axioms. Numeric side conditions and full K/ZFC interpretation remain to be checked.'}
(BASE/'reverse-result.json').write_text(json.dumps(rec,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:rec[k] for k in ('status','nodes','formula_terms','certificate_bytes','resources','altered_final_rejected','sha256')}))

