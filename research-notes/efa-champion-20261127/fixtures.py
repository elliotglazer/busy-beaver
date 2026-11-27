"""Grammar certificates, semantic fixtures and exact ROM scripts for EFA."""
from pathlib import Path
import json
import rules as r
from export_rom import tok
R=Path(__file__).resolve().parent
by={n:(i,h,ps)for i,(n,h,ps)in enumerate(r.rules)}
def subst(t,env):
    if isinstance(t,str):return env[t]
    if isinstance(t,r.Pair):return r.P(subst(t.l,env),subst(t.r,env))
    return t
def ground(t):return t==0 or isinstance(t,r.Pair)and ground(t.l)and ground(t.r)
def node(name,env={},children=()):
    i,h,ps=by[name];head=subst(h,env);wanted=[subst(p,env)for p in ps]
    assert [c['tree']for c in children]==wanted,(name,wanted)
    vs=r.variables(h,*ps)
    assert all(ground(env[v])for v in vs)
    return {'tree':head,'rule':i,'args':[env[v]for v in vs],'children':list(children)}
def script(c):
    return [1]*c['rule']+[0]+[b for t in c['args']for b in tok(t)]+[b for child in c['children']for b in script(child)]
def count(c):return 1+sum(map(count,c['children']))
def nat(n):
    return node('nat-zero')if n==0 else node('nat-succ',{'n':n.r},[nat(n.r)])
def term(t):
    tag,xs=decode(t)
    if tag=='Zero':return node('term-zero')
    if tag=='Var':return node('term-var',{'i':xs[0]},[nat(xs[0])])
    if tag=='Succ':return node('term-succ',{'t':xs[0]},[term(xs[0])])
    a,b=xs;return node('term-'+tag.lower(),{'t':a,'u':b},[term(a),term(b)])
arity=dict(zip(r.names,[0,1,2,2,2,1,0,2,2,2,1,0,1,1,1,1,1,1,1,2,3,3,3,1]))
tags={r.atom(i+1):n for i,n in enumerate(r.names)}
def decode(t):
    assert isinstance(t,r.Pair)and t.l in tags
    name=tags[t.l]; n=arity[name]; args=[];z=t.r
    for i in range(n):
        if i==n-1:args.append(z)
        else:assert isinstance(z,r.Pair);args.append(z.l);z=z.r
    if n==0:assert z==0
    return name,args
def form(f):
    tag,args=decode(f)
    if tag=='Bot':return node('form-bot')
    if tag in('Eq','Lt'):
        a,b=args;return node('form-'+tag.lower(),{'t':a,'u':b},[term(a),term(b)])
    if tag=='Imp':
        a,b=args;return node('form-imp',{'a':a,'b':b},[form(a),form(b)])
    a,=args;assert tag=='All';return node('form-all',{'a':a},[form(a)])
def shift(t):
    tag,args=decode(t)
    if tag=='Zero':return t
    if tag=='Var':return r.V(r.N(args[0]))
    return r.C(tag,*map(shift,args))
def unshift(t):
    tag,args=decode(t)
    if tag=='Zero':return t
    if tag=='Var':
        n=args[0]
        if n==0:raise ValueError('term contains bound variable zero')
        assert isinstance(n,r.Pair)and n.l==0
        return r.V(n.r)
    return r.C(tag,*map(unshift,args))
def shiftproof(t):
    tag,args=decode(t);u=shift(t)
    if tag=='Zero':return node('shift-zero')
    if tag=='Var':return node('shift-var',{'i':args[0]})
    if tag=='Succ':return node('shift-succ',{'t':args[0],'u':shift(args[0])},[shiftproof(args[0])])
    a,b=args;return node('shift-'+tag.lower(),{'t':a,'u':b,'v':shift(a),'w':shift(b)},[shiftproof(a),shiftproof(b)])
def ev(e,i):
    tag,args=decode(e)
    if tag=='Shift':return node('eval-shift',{'i':i})
    if tag in('Plug','Keep'):
        t=args[0];base=tag.lower()
        return node('eval-'+base+'-zero',{'t':t})if i==0 else node('eval-'+base+'-succ',{'t':t,'i':i.r})
    assert tag=='Under'
    if i==0:return node('eval-under-zero',{'e':args[0]})
    c=ev(args[0],i.r);_,(_,_,v)=decode(c['tree'])
    return node('eval-under-succ',{'e':args[0],'i':i.r,'t':v,'u':shift(v)},[c,shiftproof(v)])
def actt(e,t):
    tag,args=decode(t)
    if tag=='Zero':return node('action-zero',{'e':e})
    if tag=='Var':
        p=ev(e,args[0]);_,(_,_,v)=decode(p['tree'])
        return node('action-var',{'e':e,'i':args[0],'t':v},[p])
    cs=[actt(e,a)for a in args];vs=[decode(p['tree'])[1][2]for p in cs]
    if tag=='Succ':return node('action-succ',{'e':e,'t':args[0],'u':vs[0]},cs)
    return node('action-'+tag.lower(),{'e':e,'t':args[0],'u':args[1],'v':vs[0],'w':vs[1]},cs)
def actf(e,f):
    tag,args=decode(f)
    if tag=='Bot':return node('actionf-bot',{'e':e})
    if tag in('Eq','Lt'):
        cs=[actt(e,a)for a in args];vs=[decode(p['tree'])[1][2]for p in cs]
        return node('actionf-'+tag.lower(),{'e':e,'t':args[0],'u':args[1],'v':vs[0],'w':vs[1]},cs)
    if tag=='Imp':
        cs=[actf(e,a)for a in args];vs=[decode(p['tree'])[1][2]for p in cs]
        return node('actionf-imp',{'e':e,'a':args[0],'b':args[1],'c':vs[0],'d':vs[1]},cs)
    assert tag=='All';c=actf(r.Un(e),args[0]);v=decode(c['tree'])[1][2]
    return node('actionf-all',{'e':e,'a':args[0],'b':v},[c])
def bounded(f):
    tag,args=decode(f)
    if tag=='Bot':return node('bounded-bot')
    if tag in('Eq','Lt'):
        a,b=args;return node('bounded-'+tag.lower(),{'t':a,'u':b},[term(a),term(b)])
    if tag=='Imp':
        a,b=args;return node('bounded-imp',{'a':a,'b':b},[bounded(a),bounded(b)])
    assert tag=='All'
    tag2,(guard,body)=decode(args[0]);assert tag2=='Imp'
    tag3,(var,u)=decode(guard);assert tag3=='Lt'and var==r.V(0)
    t=unshift(u);return node('bounded-all',{'t':t,'u':u,'a':body},[term(t),shiftproof(t),bounded(body)])
fixtures=[]
def add(name,c):fixtures.append({'name':name,'goal':tok(c['tree']),'script':script(c),'nodes':count(c)})
z=r.zero;one=r.S(z);v0=r.V(0);v1=r.V(r.N(0))
add('binary-power-term',term(r.Pow(r.S(one),v1)))
f=r.All(r.Eq(v1,v0));p=actf(r.Pl(r.S(v0)),f)
assert decode(p['tree'])[1][2]==r.All(r.Eq(r.S(v1),v0))
add('capture-avoiding-substitution',p)
bd=r.All(r.Im(r.Lt(v0,r.S(v1)),r.Eq(r.Pow(v0,one),v0)))
add('bounded-formula-with-parameter',bounded(bd))
add('power-base',node('pow-zero',{'t':v0},[term(v0)]))
add('power-successor',node('pow-succ',{'t':r.S(one),'u':v0},[term(r.S(one)),term(v0)]))
add('order-definition',node('order-definition',{'t':v0,'u':r.S(v1),'v':shift(v0),'w':shift(r.S(v1))},[term(v0),term(r.S(v1)),shiftproof(v0),shiftproof(r.S(v1))]))
body=r.Lt(v0,r.Pow(r.S(one),v1));p0=actf(r.Pl(z),body);pS=actf(r.Ke(r.S(v0)),body)
base=decode(p0['tree'])[1][2];step=decode(pS['tree'])[1][2]
add('parameterized-bounded-induction',node('bounded-induction',{'a':body,'b':base,'c':step},[bounded(body),p0,pS]))
eq=r.Eq(z,z);refl=node('eq-refl',{'t':z},[term(z)])
K=node('hilbert-K',{'a':eq,'b':r.false},[form(eq),form(r.false)])
add('modus-ponens',node('modus-ponens',{'a':eq,'b':r.Im(r.false,eq)},[refl,K]))
gen=node('generalize',{'a':eq},[refl]);add('generalization',gen)
result=actf(r.Pl(one),eq)
add('forall-elimination',node('forall-elim',{'a':eq,'b':eq,'t':one},[form(eq),term(one),result]))
# Invalid bounded guards, unrestricted quantifier, malformed index.
negative=[]
for label,bad in [('unbounded-universal',r.All(r.Eq(v0,v0))),('self-dependent-bound',r.All(r.Im(r.Lt(v0,r.S(v0)),r.Eq(v0,v0))))]:
    try:bounded(bad)
    except (AssertionError,ValueError,TypeError):negative.append(label)
    else:raise AssertionError('bounded checker accepted '+label)
assert len(negative)==2
(R/'rom/fixtures.json').write_text(json.dumps(fixtures,separators=(',',':'))+'\n',encoding='ascii')
(R/'rom/grammar-checks.json').write_text(json.dumps({'fixtures':len(fixtures),'negative_bound_tests':negative,'capture_avoiding_nested_substitution':True,'rule_count':len(r.rules)},indent=2)+'\n',encoding='utf-8')
print(json.dumps({'fixtures':[(f['name'],f['nodes'],len(f['script']))for f in fixtures],'negative':negative}))
