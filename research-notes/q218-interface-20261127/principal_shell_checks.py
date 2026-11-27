"""Recover every normalized quantifier boundary without supplying any UI annotation separately."""
from principal_shells import principal_heads
from minor_completion import Objects,Closure,put_tree,obj,q
from minor_completion_checks import fixture
from shallow_ui_normal import annotation,read_ast,transform
from horn import num


def lookup(d,tree):
    stack,values = [(tree,False)],[]
    while stack:
        n,done = stack.pop()
        if not done and len(n)>1:
            stack.append((n,True))
            stack.extend((c,False) for c in reversed(n[1:]))
        else:
            k = len(n)-1
            kids = values[-k:] if k else []
            if k:
                del values[-k:]
            values.append(d.ids.get((n[0],*kids)))
    return values[0]


def audit(rows):
    out,_,_,M = transform(rows)
    d = Objects()
    shells=set()
    for r,a,_ in out:
        if r in (4,5):
            shells.add(put_tree(d,obj(a[1])))
        elif r == 6:
            shells.add(put_tree(d,obj(a[2])))
        elif r == 10:
            shells.add(put_tree(d,obj(a)))
    before = len(d.nodes)
    heads,gens,stock = principal_heads(d,shells,M)
    assert len(stock) == 1+2*M+2*M*M
    chart=Closure(d)
    for r,a,ann in out:
        if r not in (4,5,6,7,8,10):
            continue
        root = lookup(d,obj(a))
        if r == 10:
            assert (lookup(d,obj(a[2])),root) in gens
            continue
        assert root in heads
        if r == 4:
            src = a[1]
            x = lookup(d,num(src[1]))
            t = lookup(d,obj(read_ast(ann[1:],"t")))
            body = lookup(d,obj(src[2]))
            dest = lookup(d,obj(a[2]))
            assert t in stock and chart.local(("SF",x,t,body,dest)) is not None
        elif r == 6:
            x=lookup(d,num(a[2][1]))
            assert chart.local(("NF",x,lookup(d,obj(a[1])))) is not None
    return len(out),len(shells),before,len(stock),len(d.nodes),len(heads)


def main():
    rows,_=fixture(4)
    print("normalized rows/shells/frozen nodes/stock/completed nodes/candidate heads",audit(rows))
    d=Objects()
    a=q.Eq(q.Var(0),q.Var(0))
    u=q.All(0,a)
    t=q.Mul(q.Var(1),q.Var(2))
    target=q.Imp(u,q.Eq(t,t))
    shell=put_tree(d,obj(u))
    assert lookup(d,obj(target)) is None
    heads,gens,stock=principal_heads(d,[shell],3)
    assert lookup(d,obj(target)) in heads
    print("one principal universal generated its previously absent product-substitution head from",len(stock),"terms")
    # V with an active free variable remains a syntactic candidate only.
    v = d.ids[("V",d.ids[("O",)])]
    eq = d.ids[("E",v,v)]
    assert Closure(d).local(("NF",d.ids[("O",)],eq)) is None
    print("vacuity side condition remains enforced by the original auxiliary checker")

if __name__=="__main__":
    main()
