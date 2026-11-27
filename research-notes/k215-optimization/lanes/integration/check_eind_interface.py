"""Complete finite Eind interfaces by checked instantiation of pinned lemmas.
Imported lemma schemas are replayed independently; instances retain exact guards.
This compact linked certificate is not a Lean/Rocq kernel certificate.
"""
from pathlib import Path
import json,gzip,hashlib,ast,itertools
from functools import lru_cache
H=Path(__file__).resolve().parent
special_source=(H/'check_neighborhood_specialization.py').read_text()
exec(compile(special_source.split("\na,b,v,d,w=map(u.P,")[0],str(H/'check_neighborhood_specialization.py'),'exec'))
transport_source=(H/'check_neighborhood_transport.py').read_text()
a,b,v=map(u.P,('a','b','v'))
# Replay the frozen primitive dependencies, using their reviewed guard manifests.
verifier=next(n for n in ast.parse(transport_source).body if isinstance(n,ast.FunctionDef)and n.name=='verify')
code=ast.unparse(verifier).replace('def verify(cert, expected):','def verify(cert, expected, conditions):')
code=code.replace("ass = {(a, b), (v, a), (v, b)} if name.endswith('generic') else set()",'ass = conditions[name]')
exec(compile(code,'primitive-dependency-verifier','exec'))
def expand(cert):
    ts=[]
    for row in cert['terms']:ts.append(tuple(row)if row[0]in('zero','parameter')else(row[0],*[ts[i]for i in row[1:]]))
    return ts
files={
 'transport':(H/'neighborhood-transport-certificate.json','c24bdd5f855a680ffc3f04f752e9885d028466e5810f890f117d412b87d1068d'),
 'special':(H/'neighborhood-specialization-certificate.json.gz','6511f0f67eedf97beea9ab78eb65723a2afd36ce2adbeaa00152f94e35c5c685'),
 'common':(L/'equality-seed/neighborhood-common-probe-certificate.json','10b0e5f5aa78826f12dd9aec471f884b4d80fd04ba7d6f5da7a4e51d966d6569')}
deps={}
for name,(path,pin)in files.items():
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
    cert=json.loads(gzip.decompress(raw)if path.suffix=='.gz'else raw);ts=expand(cert)
    goals={n:ts[i]for n,i in cert['goals'].items()}
    if name=='special':conditions={n:{(ts[x],ts[y])for x,y in pairs}for n,pairs in cert['conditions'].items()}
    elif name=='transport':conditions={n:({(a,b),(v,a),(v,b)}if n.endswith('generic')else set())for n in goals}
    else:conditions={n:set()for n in goals}
    verify(cert,goals,conditions)
    deps[name]={'path':str(path),'sha256':pin,'goals':goals,'conditions':conditions}

instances=[];instance_cache={}
@lru_cache(None)
def subst(t,mapping):
    env=dict(mapping)
    if t[0]=='parameter':return env[t[1]]
    if t[0]=='zero':return t
    return(t[0],*[subst(x,mapping)for x in t[1:]])
def lemma(dep,name,**env):
    mapping=tuple(sorted(env.items()));key=(dep,name,mapping)
    if key in instance_cache:return instance_cache[key]
    goal=subst(deps[dep]['goals'][name],mapping)
    guards=[(subst(x,mapping),subst(y,mapping))for x,y in deps[dep]['conditions'][name]]
    i=len(instances);instances.append({'dependency':dep,'output':name,'substitution':env,'goal':goal,'guards':guards})
    node=u.put('lemma:'+str(i),goal)
    instance_cache[key]=node;return node
old_ax=u.ax_formula
u.ax_formula=lambda name,args:instances[int(name.split(':')[1])]['goal']if name.startswith('lemma:')else old_ax(name,args)
Add=lambda x,y:('add',x,y)
Succ=lambda x:('succ',x)
Aux=lambda x,y:Succ(Add(x,y))
def clauses(v,a,b):return Q(v,bi('first',v,a,b)),Q(v,bi('second',v,a,b))
def Ev(v,a,b):return And(*clauses(v,a,b))
def Eind(a,b):return Ev(Aux(a,b),a,b)
def clause_alpha(kind,v,w,a,b):
    label='Bin'if kind=='first'else'Bout'
    if v==w:return u.ident(Q(v,bi(kind,v,a,b)))
    if a==b:return lemma('special',label+'_alpha_a_eq_b',a=a,v=v,w=w)
    return lemma('special',label+'_alpha_generic',a=a,b=b,v=v,w=w)
def ev_alpha(v,w,a,b):
    if v==w:return u.ident(Ev(v,a,b))
    x,y=clauses(v,a,b);h=u.hyp(And(x,y))
    q1=u.mp(clause_alpha('first',v,w,a,b),u.mp(left(x,y),h))
    q2=u.mp(clause_alpha('second',v,w,a,b),u.mp(right(x,y),h))
    return u.ded(h,and_intro(q1,q2))
def clause_spec(kind,v,d,a,b):
    label='Bin'if kind=='first'else'Bout'
    if a==b:return lemma('special',label+'_spec_a_eq_b',a=a,v=v,d=d)
    if d==a:return lemma('special',label+'_spec_d_eq_a',a=a,b=b,v=v)
    if d==b:return lemma('special',label+'_spec_d_eq_b',a=a,b=b,v=v)
    return lemma('special',label+'_spec_generic',a=a,b=b,v=v,d=d)
def mem_rewrite(kind,a,b,d):
    atom0=R(d,a)if kind=='first'else R(a,d)
    atom1=R(d,b)if kind=='first'else R(b,d)
    if a==b:return u.mp(u.ax('K',I(atom0,atom1),Eind(a,b)),u.ident(atom0))
    w=Succ(Add(Aux(a,b),d));h=u.hyp(Eind(a,b))
    e=u.mp(ev_alpha(Aux(a,b),w,a,b),h);x,y=clauses(w,a,b)
    q=u.mp(left(x,y)if kind=='first'else right(x,y),e)
    iff=u.mp(clause_spec(kind,w,d,a,b),q)
    return u.ded(h,u.mp(left(I(atom0,atom1),I(atom1,atom0)),iff))
def euclid(a,b,c):
    w=Succ(Add(Add(Aux(c,a),Aux(c,b)),Aux(a,b)))
    h=u.hyp(Eind(c,a));k=u.hyp(Eind(c,b))
    ca=u.mp(ev_alpha(Aux(c,a),w,c,a),h)
    cb=u.mp(ev_alpha(Aux(c,b),w,c,b),k)
    ac=u.mp(lemma('common','Ev_symmetry',v=w,a=c,b=a),ca)
    ab=u.mp(u.mp(lemma('common','Ev_transitivity',v=w,a=a,b=c,c=b),ac),cb)
    return u.ded(h,u.ded(k,u.mp(ev_alpha(w,Aux(a,b),a,b),ab)))
def eind_vac(a,b,c):
    v=Aux(a,b)
    if c!=v:return vac(c,Eind(a,b))
    w=Succ(Add(v,c));h=u.hyp(Eind(a,b))
    e=u.mp(ev_alpha(v,w,a,b),h)
    qe=u.mp(vac(c,Ev(w,a,b)),e)
    return u.ded(h,u.mp(u.normal(c,ev_alpha(w,v,a,b)),qe))

a,b,c,d=map(u.P,('a','b','c','d'));outputs={};goals={};conditions={}
def save(name,p,goal,ass):
    assert u.form(p)==goal and not u.nodes[p]['open']
    outputs[name]=p;goals[name]=goal;conditions[name]=set(ass)
for suffix,x,y,z,ass in [('generic',a,b,d,[(a,b),(d,a),(d,b)]),('d_eq_a',a,b,a,[(a,b)]),('d_eq_b',a,b,b,[(a,b)]),('a_eq_b',a,a,d,[])]:
    for kind,label in [('first','Eind_el_r'),('second','Eind_el_l')]:
        atom0=R(z,x)if kind=='first'else R(x,z);atom1=R(z,y)if kind=='first'else R(y,z)
        save(label+'_'+suffix,mem_rewrite(kind,x,y,z),I(Eind(x,y),I(atom0,atom1)),ass)
for suffix,x,y,z in [('distinct',a,b,c),('a_eq_b',a,a,c),('a_eq_c',a,b,a),('b_eq_c',a,b,b),('all_equal',a,a,a)]:
    labels=sorted({x,y,z},key=repr);ass=list(itertools.combinations(labels,2))
    save('Eind_euclid_'+suffix,euclid(x,y,z),I(Eind(z,x),I(Eind(z,y),Eind(x,y))),ass)
for suffix,x,y,z,ass in [('generic',a,b,c,[(a,b),(c,a),(c,b),(c,Aux(a,b))]),('bound_collision',a,b,Aux(a,b),[(a,b)]),('a_eq_b',a,a,c,[(c,a),(c,Aux(a,a))]),('both_collisions',a,a,Aux(a,a),[])]:
    save('Eind_vac_'+suffix,eind_vac(x,y,z),I(Eind(x,y),Q(z,Eind(x,y))),ass)
for suffix,x,y,ass in [('generic',a,b,[(a,b)]),('diagonal',a,a,[])]:
    env={'a':x,'v':Aux(x,y)}
    if x!=y:env['b']=y
    p=lemma('transport','E_to_Ev_'+suffix,**env)
    save('Eq_Eind_'+suffix,p,I(E(x,y),Eind(x,y)),ass)
    p=lemma('transport','exists_Ev_'+suffix,**env)
    save('Eind_ex_'+suffix,p,Ex(x,Eind(x,y)),ass)
assert u.validate()
# Serialize only the used new proof nodes; imported proofs remain pinned reusable lemmas.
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
links=[{'dependency':r['dependency'],'output':r['output'],'substitution':{k:term(x)for k,x in r['substitution'].items()}}for r in instances]
cert={'format':'linked-hilbert-v1','terms':terms,'nodes':nodes,'outputs':{n:ids[i]for n,i in outputs.items()},'goals':{n:term(g)for n,g in goals.items()},'conditions':{n:[[term(x),term(y)]for x,y in sorted(ass,key=repr)]for n,ass in conditions.items()},'instances':links,'dependencies':{n:{'path':r['path'],'sha256':r['sha256']}for n,r in deps.items()},'arithmetic':'add and succ are natural-number addition and successor; Aux(a,b)=succ(add(a,b)).'}
# Independent axiom reconstruction is reused from the primitive verifier, not the builder.
rebuild_ast=next(n for n in ast.walk(verifier)if isinstance(n,ast.FunctionDef)and n.name=='rebuild')
ii=lambda x,y:('I',x,y);qq=lambda x,y:('Q',x,y);rr=lambda x,y:('R',x,y);ee=lambda x,y:('E',x,y)
ff=rr(('zero',),('zero',));nn=lambda x:ii(x,ff);ex=lambda i,x:nn(qq(i,nn(x)))
exec(compile(ast.Module(body=[rebuild_ast],type_ignores=[]),'independent-axioms','exec'))
def final_verify(cert,expected,assumptions):
    ts=expand(cert);linked=[];lg=[]
    def sub(t,env):
        if t[0]=='parameter':return env[t[1]]
        if t[0]=='zero':return t
        return(t[0],*[sub(x,env)for x in t[1:]])
    for r in cert['instances']:
        dep=deps[r['dependency']];env={k:ts[i]for k,i in r['substitution'].items()};name=r['output']
        linked.append(sub(dep['goals'][name],env))
        lg.append([(sub(x,env),sub(y,env))for x,y in dep['conditions'][name]])
    done=[]
    for k,(rule,f,ps,ar)in enumerate(cert['nodes']):
        assert all(0<=i<k for i in ps);f=ts[f];args=[ts[i]for i in ar]
        if rule=='mp':assert not args and len(ps)==2 and done[ps[0]]==ii(done[ps[1]],f)
        elif rule=='gen':assert len(ps)==len(args)==1 and f==qq(args[0],done[ps[0]])
        elif rule.startswith('lemma:'):assert not args and not ps and f==linked[int(rule.split(':')[1])]
        else:assert not ps and f==rebuild(rule,args)
        done.append(f)
    @lru_cache(None)
    def positive(t):return t[0]in('R','Q','E','succ')or t[0]in('I','add')and any(positive(x)for x in t[1:])
    @lru_cache(None)
    def bound(x,y):
        if x==y:return 0
        if x[0]not in('I','R','Q','E','succ','add'):return -1
        strict=x[0]in('R','Q','E','succ')or x[0]=='I'and any(positive(z)for z in x[1:])
        for child in x[1:]:
            b=bound(child,y)
            if b>=0:return max(b,int(strict))
        return -1
    def neq(x,y,ass):return(x,y)in ass or(y,x)in ass or bound(x,y)==1 or bound(y,x)==1
    assert not neq(a,a,set())
    counts={}
    for name,k in cert['outputs'].items():
        assert done[k]==expected[name]==ts[cert['goals'][name]]
        actual={(ts[x],ts[y])for x,y in cert['conditions'][name]};assert actual==assumptions[name]
        seen=set();todo=[k];count=0
        while todo:
            j=todo.pop()
            if j in seen:continue
            seen.add(j);rule,_,ps,ar=cert['nodes'][j];todo.extend(ps)
            if rule=='SafeSeed':x,y,m=[ts[i]for i in ar];guards=[(m,x),(m,y)]
            elif rule.startswith('lemma:'):guards=lg[int(rule.split(':')[1])]
            else:guards=[]
            for x,y in guards:assert neq(x,y,actual),(name,rule,x,y);count+=1
        counts[name]=count
    return counts
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1_000_000
checks=final_verify(json.loads(raw),goals,conditions)
wrong=dict(goals);wrong['Eind_vac_bound_collision']=I(Eind(a,b),Q(Aux(a,b),N(Eind(a,b))))
try:final_verify(json.loads(raw),wrong,conditions)
except AssertionError:pass
else:raise AssertionError('wrong bound-collision endpoint accepted')
(H/'eind-interface-certificate.json').write_bytes(raw)
result={'status':'PASS','local_nodes':len(nodes),'lemma_instances':len(instances),'stored_bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'outputs':list(outputs),'guard_checks':checks,'dependency_nodes_replayed':sum(len(json.loads(gzip.decompress(path.read_bytes())if path.suffix=='.gz'else path.read_bytes())['nodes'])for path,pin in files.values()),'scope':'Compact linked Hilbert certificate. Every pinned dependency replayed at primitive level; every instantiated guard checked using natural addition/successor and native constructor bounds. No G or primitive E symmetry. No Lean/Rocq kernel certificate or complete K/ZFC endpoint yet.','negative_control':'Altered bound-collision conclusion rejected.'}
(H/'eind-interface-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
