"""Modal T from the one-box-shorter local-request K seed.
Small research Hilbert certificate; no proof-assistant theorem claimed.
"""
from pathlib import Path
import ast,importlib.util,json,hashlib
from functools import lru_cache
H=Path(__file__).resolve().parent;L=H.parent
spec=importlib.util.spec_from_file_location('hilbert',L/'logical-basis/upstream_check_derivation.py')
u=importlib.util.module_from_spec(spec);spec.loader.exec_module(u)
I,Q,R,E,N,Ex=u.I,u.Q,u.R,u.E,u.N,u.Ex
base=u.ax_formula

def sr(b,k,m):return Q(b,I(Q(b,I(R(b,k),m)),m))
def sc(a,b,k,m):
    sub=Q(k,I(R(k,a),R(k,b)))
    rr=Q(a,I(sub,sr(b,k,m)))
    return Q(b,I(R(b,k),N(Q(a,I(rr,m)))))
def lr(b,k,m):return I(Q(b,I(R(b,k),m)),m)
def core(a,b,k):return Q(k,I(sc(a,b,k,k),N(lr(b,k,k))))
def bundle(a,b,k):return N(I(I(E(a,b),Q(k,E(a,b))),I(I(R(a,b),Q(k,R(a,b))),core(a,b,k))))
def ax(rule,args):
    if rule=='LocalSeed':return bundle(*args)
    if rule=='DNE':x,=args;return I(N(N(x)),x)
    if rule=='rho4':i,j,x=args;return I(Q(i,Q(j,x)),Q(j,Q(i,x)))
    assert rule in ('K','S','rho1','rho2','rho6')
    return base(rule,args)
u.ax_formula=ax
modal=ast.parse((L/'equality-seed/check_modal.py').read_text())
wanted={'compose','contrapose','under_antecedent','negvac','impvac','allvac','exvac','t_from_negative_diamond'}
exec(compile(ast.Module(body=[n for n in modal.body if isinstance(n,ast.FunctionDef) and n.name in wanted],type_ignores=[]),'modal-logical-helpers','exec'))

def atomic(which,x,y,i):
    delta=I(E(x,y),Q(i,E(x,y)));rel=I(R(x,y),Q(i,R(x,y)))
    j=core(x,y,i);target=delta if which=='E'else rel;nt=u.hyp(N(target))
    if which=='E':
        hd=u.hyp(delta);arrow=u.ded(hd,u.mp(u.efq(I(rel,j)),u.mp(nt,hd)))
    else:
        hr=u.hyp(rel);tail=u.ded(hr,u.mp(u.efq(j),u.mp(nt,hr)))
        arrow=u.mp(u.ax('K',I(rel,j),delta),tail)
    return u.mp(u.ax('DNE',target),u.ded(nt,u.mp(u.ax('LocalSeed',x,y,i),arrow)))
@lru_cache(None)
def vac(i,f):
    if f==u.F:return u.efq(Q(i,f))
    if f[0]=='R':return atomic('R',f[1],f[2],i)
    if f[0]=='E':return atomic('E',f[1],f[2],i)
    if f[0]=='I':return impvac(i,f[1],f[2],vac(i,f[1]),vac(i,f[2]))
    if f[0]=='Q':return allvac(i,f[1],f[2],vac(i,f[2]))
    raise AssertionError('Formula required')

def diamond(b,f):
    k=N(f);request=lr(b,k,k);rr=I(f,Ex(b,f));cl=sc(b,b,k,k)
    hr=u.hyp(request);hf=u.hyp(f);hqn=u.hyp(Q(b,N(f)))
    qconditional=u.mp(u.normal(b,u.ax('K',N(f),R(b,k))),hqn)
    nf=u.mp(hr,qconditional);contr=u.mp(nf,hf)
    rr_from_lr=u.ded(hr,u.ded(hf,u.ded(hqn,contr)))
    assert u.form(rr_from_lr)==I(request,rr)
    # Project the local seed core.
    j=core(b,b,k);hj=u.hyp(j)
    delta=I(E(b,b),Q(k,E(b,b)));rel=I(R(b,b),Q(k,R(b,b)))
    tail=u.mp(u.ax('K',j,rel),hj)
    arrow=u.mp(u.ax('K',I(rel,j),delta),tail)
    nj=u.ded(hj,u.mp(u.ax('LocalSeed',b,b,k),arrow))
    # The desired implication is fresh at its own larger negated code k.
    vr=impvac(k,f,Ex(b,f),vac(k,f),exvac(k,b,f,vac(k,f)))
    nr=u.hyp(N(rr));nrequest=u.mp(contrapose(rr_from_lr),nr)
    cl_nr=u.mp(u.ax('K',N(request),cl),nrequest)
    to_j=compose(negvac(k,rr,vr),u.normal(k,u.ded(nr,cl_nr)))
    hn=u.hyp(N(rr));out=u.mp(u.ax('DNE',rr),u.ded(hn,u.mp(nj,u.mp(to_j,hn))))
    assert u.form(out)==rr and not u.nodes[out]['open']
    return out

a,b,d=map(u.P,('a','b','d'))
examples={'atomic':R(b,d),'implication':I(R(b,d),R(d,a)),'quantified':Q(a,I(R(b,a),R(a,d)))}
outputs={};goals={}
for label,f in examples.items():
    outputs[label+'_diamond']=diamond(b,f);goals[label+'_diamond']=I(f,Ex(b,f))
    outputs[label+'_T']=t_from_negative_diamond(b,f,diamond(b,N(f)));goals[label+'_T']=I(Q(b,f),f)
assert u.validate()
needed=set();todo=list(outputs.values())
while todo:
    i=todo.pop()
    if i not in needed:needed.add(i);todo.extend(u.nodes[i]['parents'])
order=sorted(needed);ids={i:j for j,i in enumerate(order)};terms=[];ti={}
def term(t):
    if t in ti:return ti[t]
    row=list(t)if t[0]in('zero','parameter')else[t[0],*[term(x)for x in t[1:]]]
    i=len(terms);terms.append(row);ti[t]=i;return i
nodes=[]
for i in order:
    n=u.nodes[i];assert not n['open']
    nodes.append([n['rule'],term(n['formula']),[ids[j]for j in n['parents']],[term(x)for x in n['args']]])
cert={'terms':terms,'nodes':nodes,'outputs':{k:ids[v]for k,v in outputs.items()},'goals':{k:term(v)for k,v in goals.items()},'schema':'Local request removes only the outer forall_b from the initial old request. Inner closure is unchanged.'}
# Independent reconstruction, with separate constructor definitions.
def verify(cert,expected):
    ts=[]
    for row in cert['terms']:ts.append(tuple(row)if row[0]in('zero','parameter')else(row[0],*[ts[j]for j in row[1:]]))
    im=lambda x,y:('I',x,y);qu=lambda i,x:('Q',i,x);at=lambda x,y:('R',x,y);eq=lambda x,y:('E',x,y)
    false=at(('zero',),('zero',));nt=lambda x:im(x,false);exists=lambda i,x:nt(qu(i,nt(x)))
    def rebuild(r,v):
        if r=='K':x,y=v;return im(x,im(y,x))
        if r=='S':x,y,z=v;return im(im(x,im(y,z)),im(im(x,y),im(x,z)))
        if r=='DNE':x,=v;return im(nt(nt(x)),x)
        if r=='rho1':i,j=v;return exists(i,eq(i,j))
        if r=='rho2':i,x,y=v;return im(qu(i,im(x,y)),im(qu(i,x),qu(i,y)))
        if r=='rho4':i,j,x=v;return im(qu(i,qu(j,x)),qu(j,qu(i,x)))
        if r=='rho6':i,x=v;return im(exists(i,qu(i,x)),x)
        if r=='LocalSeed':
            a,b,k=v
            subset=qu(k,im(at(k,a),at(k,b)))
            oldreq=qu(b,im(qu(b,im(at(b,k),k)),k))
            resid=qu(a,im(subset,oldreq))
            clos=qu(b,im(at(b,k),nt(qu(a,im(resid,k)))))
            local=im(qu(b,im(at(b,k),k)),k)
            j=qu(k,im(clos,nt(local)))
            return nt(im(im(eq(a,b),qu(k,eq(a,b))),im(im(at(a,b),qu(k,at(a,b))),j)))
        raise AssertionError(r)
    @lru_cache(None)
    def positive(t):return t[0]in('R','E','Q','succ')or t[0]=='I'and any(positive(x)for x in t[1:])
    @lru_cache(None)
    def greater(x,y):
        if x==y or x[0]not in('I','Q','R','E'):return False
        return any(greater(z,y)or(z==y and (x[0]!='I'or any(positive(w)for w in x[1:])))for z in x[1:])
    done=[];guards=0
    for j,(r,f,ps,ar)in enumerate(cert['nodes']):
        assert all(0<=i<j for i in ps);f=ts[f];v=[ts[i]for i in ar]
        if r=='mp':assert len(ps)==2 and not v and done[ps[0]]==im(done[ps[1]],f)
        elif r=='gen':assert len(ps)==len(v)==1 and f==qu(v[0],done[ps[0]])
        else:
            assert not ps and f==rebuild(r,v)
            if r=='LocalSeed':
                a,b,k=v
                assert greater(k,a)and greater(k,b),(r,j)
                guards+=2
        done.append(f)
    for name,j in cert['outputs'].items():assert done[j]==expected[name]==ts[cert['goals'][name]]
    return guards
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1000000
checks=verify(json.loads(raw),goals)
wrong=dict(goals);wrong['atomic_T']=N(goals['atomic_T'])
try:verify(json.loads(raw),wrong)
except AssertionError:pass
else:raise AssertionError('Altered T accepted')
(H/'local-seed-modal-certificate.json').write_bytes(raw)
result={'status':'PASS','nodes':len(nodes),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'guard_checks':checks,'outputs':list(outputs),'schema':cert['schema'],'scope':'Small Hilbert research certificate: MP, closed GEN, K/S/DNE, rho2/rho4/rho6 and guarded LocalSeed. General schema supplied by structural formula recursion and freshness bounds; examples stored. No old SafeSeed, modal T axiom, equality symmetry, or new kernel certificate.'}
(H/'local-seed-modal-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
