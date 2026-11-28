"""Independently construct finite ground witnesses, preserving shared MP premises."""
from b_detector_goal import *
by={name:(i,h,ps)for i,(name,h,ps)in enumerate(m.rules)}
def sub(t,env):
    if isinstance(t,str):return env[t]
    if isinstance(t,m.Pair):return P(sub(t.l,env),sub(t.r,env))
    return t
def nd(name,env=None,children=()):
    env=env or {};i,h,ps=by[name];vs=m.variables(h,*ps)
    assert set(vs)==set(env)
    concrete=sub(h,env)
    assert [c[0] for c in children] == [sub(p,env) for p in ps],name
    bits=[1]*i+[0]
    for x in vs:bits.extend(tok(env[x],[]))
    for c in children:bits.extend(c[1])
    assert set(bits)<={0,1}
    return concrete,bits,1+sum(c[2] for c in children)
def rowappend(xs,a,prior,just):
    return nd('rows-cons',{'a':a,'xs':xs},[prior,just])
def rootof(p):
    assert p[0].l==m.D(0).l
    return p[0].r
def member(xs,j):
    if j==0:return nd('member-head',{'a':xs.l,'xs':xs.r})
    prev=member(xs.r,j-1)
    return nd('member-tail',{'a':prev[0].r.l,'b':xs.l,'xs':xs.r},[prev])
def build():
    examples=[]
    for label,(idx,h,ps) in by.items():
        if label.startswith('basic-'):examples.append((label,nd(label)))
    z=nd('term-zero');a=E(zero,zero);fa=nd('form-eq',{'t':zero,'u':zero},[z,z])
    ax=nd('eq-refl',{'t':zero},[z]);ka=nd('hilbert-K',{'a':a,'b':a},[fa,fa])
    xs=0;pr=nd('rows-empty');form=None
    for cert in [ax,ka]:
        form=rootof(cert);j=nd('just-axiom',{'a':form,'xs':xs},[cert])
        pr=rowappend(xs,form,pr,j);xs=P(form,xs)
    # Major is old K, minor is the first equality. Reference the equality twice.
    form=I(a,a);js=nd('just-mp',{'a':a,'b':form,'xs':xs},[member(xs,1),member(xs,0)])
    pr=rowappend(xs,form,pr,js);xs=P(form,xs)
    js=nd('just-mp',{'a':a,'b':a,'xs':xs},[member(xs,2),member(xs,0)])
    pr=rowappend(xs,a,pr,js);xs=P(a,xs)
    js=nd('just-gen',{'a':a,'xs':xs},[member(xs,0)])
    pr=rowappend(xs,All(a),pr,js);xs=P(All(a),xs)
    examples.append(('five-shared-rows-with-gen',pr))
    t=zero;pr=nd('numeral-zero')
    for _ in range(11):
        pr=nd('numeral-succ',{'n':t},[pr]);t=S(t)
    assert pr[2]==12
    examples.append(('eleven-unary-successors',pr))
    # This new syntax is bounded; its bound is a shifted outer free variable.
    tv=v(0);u=v(1);tt=nd('term-var',{'i':0},[nd('nat-zero')])
    sh=nd('shift-var',{'i':0});bd=nd('bounded-bot')
    examples.append(('bound-outer-variable',nd('bounded-all',{'t':tv,'u':u,'a':Bot()},[tt,sh,bd])))
    data=[{'name':name,'goal':tok(p[0],[]),'script':p[1],'records':p[2]} for name,p in examples]
    return data
if __name__=='__main__':
    examples=build();raw=(json.dumps(examples,separators=(',',':'))+'\n').encode()
    f=HERE/'b_detector_fixtures.json'
    if f.exists():assert f.read_bytes()==raw
    else:f.write_bytes(raw)
    print(json.dumps({'count':len(examples),'basic':len([x for x in examples if x['name'].startswith('basic-')]),
        'biggest_script':max(len(x['script']) for x in examples),'hash':hashlib.sha256(raw).hexdigest()}))
