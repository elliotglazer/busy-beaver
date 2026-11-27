"""Small schematic Hilbert certificate for the K-request -> modal T argument.
No G or primitive equality manipulation is permitted by either checker.
K/S/DNE are explicit derived propositional interfaces from unchanged rho8.
MatrixVac is an explicit interface for native-code self-label freshness.
This is not a Lean/Rocq proof and not a fully numeric K-calculus certificate.
"""
import importlib.util, json, hashlib
from pathlib import Path
BASE=Path(__file__).parent
SOURCE=BASE.parent/'logical-basis'/'upstream_check_derivation.py'
s=importlib.util.spec_from_file_location('hilbert_base',SOURCE)
u=importlib.util.module_from_spec(s); s.loader.exec_module(u)
I,Q,R,E,N,Ex=u.I,u.Q,u.R,u.E,u.N,u.Ex


def bundle(b,m):
    delta=I(E(b,b),Q(m,E(b,b)))
    v=I(R(b,b),Q(m,R(b,b)))
    return N(I(delta,I(v,u.nks(b,b,m))))


def permitted_ax(name,a):
    if name=='K':
        x,y=a; return I(x,I(y,x))
    if name=='S':
        x,y,z=a; return I(I(x,I(y,z)),I(I(x,y),I(x,z)))
    if name=='DNE':
        x,=a; return I(N(N(x)),x)
    if name=='rho1':
        i,b=a; return Ex(i,E(i,b))
    if name=='rho2':
        i,x,y=a; return I(Q(i,I(x,y)),I(Q(i,x),Q(i,y)))
    if name=='rho4':
        i,j,x=a; return I(Q(i,Q(j,x)),Q(j,Q(i,x)))
    if name=='rho6':
        i,x=a; return I(Ex(i,Q(i,x)),x)
    if name=='MatrixVac':
        m,=a; return I(m,Q(m,m))
    if name=='Seed':
        b,m=a; return bundle(b,m)
    raise AssertionError('Disallowed resource: '+name)
u.ax_formula=permitted_ax


def compose(p,q):
    assert u.form(p)[2]==u.form(q)[1]
    a=u.form(p)[1]; h=u.hyp(a)
    return u.ded(h,u.mp(q,u.mp(p,h)))


def contrapose(p):
    _,a,b=u.form(p)
    nb=u.hyp(N(b)); ha=u.hyp(a)
    return u.ded(nb,u.ded(ha,u.mp(nb,u.mp(p,ha))))


def under_antecedent(a,p):
    _,b,c=u.form(p); hab=u.hyp(I(a,b)); ha=u.hyp(a)
    return u.ded(hab,u.ded(ha,u.mp(p,u.mp(hab,ha))))


def negvac(i,a,hv):
    assert u.form(hv)==I(a,Q(i,a))
    x=Q(i,N(Q(i,a)))
    left=compose(contrapose(u.ax('rho6',i,a)),u.ax('DNE',x))
    return compose(left,u.normal(i,contrapose(hv)))


def impvac(i,a,b,ha,hb):
    ab=I(a,b); qab=Q(i,ab)
    bq=compose(hb,u.normal(i,u.ax('K',b,a)))
    na=u.hyp(N(a)); xa=u.hyp(a)
    na_ab=u.ded(na,u.ded(xa,u.mp(u.efq(b),u.mp(na,xa))))
    naq=compose(negvac(i,a,ha),u.normal(i,na_ab))
    hab=u.hyp(ab); nq=u.hyp(N(qab)); hna=u.hyp(N(a))
    nna=u.ded(hna,u.mp(nq,u.mp(naq,hna)))
    ap=u.mp(u.ax('DNE',a),nna)
    bp=u.mp(hab,ap)
    nnq=u.ded(nq,u.mp(nq,u.mp(bq,bp)))
    return u.ded(hab,u.mp(u.ax('DNE',qab),nnq))


def allvac(i,j,a,h):
    return compose(u.normal(j,h),u.ax('rho4',j,i,a))


def exvac(i,j,a,h):
    return negvac(i,Q(j,N(a)),allvac(i,j,N(a),negvac(i,a,h)))


def closed_unbox(i,p):
    f=u.form(p); assert f[0]=='Q' and f[1]==i
    assert not u.nodes[p]['open']
    h=f[2]
    weakened=u.mp(u.ax('K',f,E(i,i)),p)
    ex=u.mp(u.existential_mono(i,weakened),u.ax('rho1',i,i))
    return u.mp(u.ax('rho6',i,h),ex)


def diamond(b,m,matrix_vacuity=None):
    # m is simultaneously the actual formula AST/code and its private label.
    req=u.req(b,m,m); cl=u.clos(b,b,m,m); j=u.nks(b,b,m)
    x=N(Q(b,I(m,N(R(b,m)))))
    ep=Ex(b,m); rr=Q(b,I(m,ep))
    assert req==Q(b,I(m,x))
    # x -> exists_b m, without assuming a definitional conjunction identity.
    nm=u.hyp(N(m)); hm=u.hyp(m)
    inner=u.ded(nm,u.ded(hm,u.mp(u.efq(N(R(b,m))),u.mp(nm,hm))))
    xep=contrapose(u.normal(b,inner))
    assert u.form(xep)==I(x,ep)
    req_rr=u.normal(b,under_antecedent(m,xep))
    assert u.form(req_rr)==I(req,rr)
    # rr is vacuous at m, via explicit matrix-vacuity interface.
    mv=u.ax('MatrixVac',m) if matrix_vacuity is None else matrix_vacuity
    rv=allvac(m,b,I(m,ep),impvac(m,m,ep,mv,exvac(m,b,m,mv)))
    assert u.form(rv)==I(rr,Q(m,rr))
    # New guarded bundle gives not nks, ignoring Delta/Vrel projections.
    hj=u.hyp(j)
    delta=I(E(b,b),Q(m,E(b,b))); v=I(R(b,b),Q(m,R(b,b)))
    vj=u.mp(u.ax('K',j,v),hj)
    dvj=u.mp(u.ax('K',I(v,j),delta),vj)
    nj=u.ded(hj,u.mp(u.ax('Seed',b,m),dvj))
    # not rr -> nks, using negation vacuity at the fresh private label.
    nrr=u.hyp(N(rr)); nr=u.mp(contrapose(req_rr),nrr)
    cl_nr=u.mp(u.ax('K',N(req),cl),nr)
    to_cl_nr=u.ded(nrr,cl_nr)
    to_j=compose(negvac(m,rr,rv),u.normal(m,to_cl_nr))
    assert u.form(to_j)==I(N(rr),j)
    nrr2=u.hyp(N(rr))
    nnrr=u.ded(nrr2,u.mp(nj,u.mp(to_j,nrr2)))
    rr_proof=u.mp(u.ax('DNE',rr),nnrr)
    out=closed_unbox(b,rr_proof)
    assert u.form(out)==I(m,Ex(b,m)) and not u.nodes[out]['open']
    return out


def negation_to_triple(a):
    na=u.hyp(N(a)); nna=u.hyp(N(N(a)))
    return u.ded(na,u.ded(nna,u.mp(nna,na)))


def t_from_negative_diamond(b,a,negative_diamond):
    assert u.form(negative_diamond)==I(N(a),Ex(b,N(a)))
    ha=u.hyp(a); na=u.hyp(N(a))
    a_nna=u.ded(ha,u.ded(na,u.mp(na,ha)))
    qa=u.hyp(Q(b,a)); nq=u.hyp(N(a))
    qnna=u.mp(u.normal(b,a_nna),qa)
    contra=u.mp(u.mp(negative_diamond,nq),qnna)
    nna=u.ded(nq,contra)
    return u.ded(qa,u.mp(u.ax('DNE',a),nna))


b,a,m=map(u.P,('b','A','M'))
d=diamond(b,m)
t1=t_from_negative_diamond(b,a,diamond(b,N(a)))
triple=N(N(N(a)))
d3=diamond(b,triple)
d1=compose(compose(negation_to_triple(a),d3),u.existential_mono(b,u.ax('DNE',N(a))))
t2=t_from_negative_diamond(b,a,d1)
outputs={'diamond_guarded':d,'universal_specialization_direct':t1,'universal_specialization_collision':t2}
goals={'diamond_guarded':I(m,Ex(b,m)),'universal_specialization_direct':I(Q(b,a),a),'universal_specialization_collision':I(Q(b,a),a)}
assert u.validate()

# A second checker reconstructs formulas independently. It does not use
# permitted_ax, the generator's validator, or its req/clos/nks constructors.
def ia(x,y):return ('I',x,y)
def qa(i,x):return ('Q',i,x)
def ra(x,y):return ('R',x,y)
def ea(x,y):return ('E',x,y)
ff=ra(('zero',),('zero',))
def na(x):return ia(x,ff)
def exa(i,x):return na(qa(i,na(x)))
def reqa(b,k,m):return qa(b,ia(m,na(qa(b,ia(m,na(ra(b,k)))))))
def closa(a,b,k,m):return qa(b,ia(ra(b,k),na(qa(a,ia(m,na(qa(a,ia(qa(k,ia(ra(k,a),ra(k,b))),reqa(b,k,m)))))))))
def reconstruct(name,args):
    if name=='K':
        x,y=args;return ia(x,ia(y,x))
    if name=='S':
        x,y,z=args;return ia(ia(x,ia(y,z)),ia(ia(x,y),ia(x,z)))
    if name=='DNE':
        x,=args;return ia(na(na(x)),x)
    if name=='rho1':
        i,x=args;return exa(i,ea(i,x))
    if name=='rho2':
        i,x,y=args;return ia(qa(i,ia(x,y)),ia(qa(i,x),qa(i,y)))
    if name=='rho4':
        i,j,x=args;return ia(qa(i,qa(j,x)),qa(j,qa(i,x)))
    if name=='rho6':
        i,x=args;return ia(exa(i,qa(i,x)),x)
    if name=='MatrixVac':
        x,=args;return ia(x,qa(x,x))
    if name=='Seed':
        b,m=args
        j=qa(m,ia(closa(b,b,m,m),na(reqa(b,m,m))))
        return na(ia(ia(ea(b,b),qa(m,ea(b,b))),ia(ia(ra(b,b),qa(m,ra(b,b))),j)))
    raise AssertionError('unknown axiom '+name)

def check(ns,outs,targets):
    for k,n in enumerate(ns):
        ps=n['parents'];r=n['rule'];f=n['formula'];op=set(n['open'])
        assert all(isinstance(p,int) and 0<=p<k for p in ps)
        if r=='hyp':
            assert not ps and op=={k} and n['args']==(k,)
        elif r=='mp':
            assert len(ps)==2
            major,minor=map(ns.__getitem__,ps)
            assert major['formula']==ia(minor['formula'],f)
            assert op==set(major['open'])|set(minor['open'])
        elif r=='gen':
            assert len(ps)==1 and not op and not ns[ps[0]]['open']
            assert f==qa(n['args'][0],ns[ps[0]]['formula'])
        else:
            assert not ps and not op and f==reconstruct(r,n['args'])
    for name,k in outs.items():
        assert not ns[k]['open'] and ns[k]['formula']==targets[name]
    return True
assert check(u.nodes,outputs,goals)
negative=dict(goals);negative['universal_specialization_direct']=I(Q(b,a),N(a))
try:check(u.nodes,outputs,negative)
except AssertionError:altered_rejected=True
else:raise AssertionError('altered conclusion accepted')
# Compact serialization shares formula subterms; no flattened large outputs.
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
assert check(pruned,po,goals)
terms=[];termids={}
def tid(t):
    if t in termids:return termids[t]
    if t[0]=='zero':rec=['zero']
    elif t[0]=='parameter':rec=['parameter',t[1]]
    else:rec=[t[0],*[tid(c) for c in t[1:]]]
    k=len(terms);terms.append(rec);termids[t]=k;return k
cn=[]
for n in pruned:
    cn.append([n['rule'],tid(n['formula']),list(n['parents']),[tid(t) for t in n['args']]])
cert={'format':'shared-formula-hilbert-v1','terms':terms,'nodes':cn,'outputs':po,'goals':{k:tid(v) for k,v in goals.items()}}
raw=json.dumps(cert,separators=(',',':')).encode()+b'\n'
assert len(raw)<2_000_000
# Verify the actually serialized compact representation after decoding.
j=json.loads(raw);ts=[]
for row in j['terms']:
    if row[0] in ('zero','parameter'):ts.append(tuple(row))
    else:ts.append((row[0],*[ts[x] for x in row[1:]]))
ns=[{'rule':r,'formula':ts[f],'parents':tuple(ps),'args':tuple(ts[x] for x in ar),'open':frozenset()} for r,f,ps,ar in j['nodes']]
assert check(ns,j['outputs'],{k:ts[x] for k,x in j['goals'].items()})
(BASE/'modal-certificate.json').write_bytes(raw)
resources=sorted(set(n['rule'] for n in pruned)-{'mp','gen','hyp'})
rec={'status':'SCHEMATIC_HILBERT_MODAL_ARGUMENT_CHECKED','nodes':len(pruned),'formula_terms':len(terms),'certificate_bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'builder_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'resources':resources,'independent_reconstruction':True,'stored_certificate_replayed':True,'altered_final_rejected':altered_rejected,'all_generalizations_closed':True,'no_G':True,'outputs':{k:{'node':po[k],'formula':goals[k]} for k in outputs},'explicit_interfaces':{'K_S_DNE':'Derived propositional interfaces of the unchanged calibrated dominated-rho8 basis; their derivations are not in this component certificate.','MatrixVac':'M -> forall_M M for actual positive formula codes M, supplied by guarded atomic vacuity and structural freshness proof; not yet numerically calibrated here.','Seed':'Exact new guarded bundle with equal input/output label b, matrix/private label M. Requires M != b.'},'branches':{'diamond_guarded':'M>0 and M!=b','universal_specialization_direct':'code(not A)!=b','universal_specialization_collision':'b=code(not A); use not not not A, whose code is strictly larger than b'},'scope':'Finite schematic Hilbert DAG with exact seed formula and theorem-only GEN. Does not prove the numeric freshness interfaces or complete K/ZFC interpretation; no machine-state claim.'}
(BASE/'modal-result.json').write_text(json.dumps(rec,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:rec[k] for k in ('status','nodes','formula_terms','certificate_bytes','resources','altered_final_rejected','sha256')}))

