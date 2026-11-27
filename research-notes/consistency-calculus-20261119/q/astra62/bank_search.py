"""Search a finite bank of explicit formulas modulo legal free term instantiation."""
from projection import project,q

def labels(t):
    out=set()
    stack=[t]
    while stack:
        a=stack.pop()
        if a[0] in ("q","v"):
            out.add(a[1])
        stack.extend(x for x in a[1:] if isinstance(x,tuple))
    return out

def replace(t, env):
    if t[0]=="v":
        return env.get(t[1],t)
    return tuple(replace(x,env) if isinstance(x,tuple) else x for x in t)

def match(pattern,target,rigid):
    env={}
    todo=[(pattern,target,frozenset())]
    while todo:
        a,b,scope=todo.pop()
        if a[0]=="v" and a[1] not in rigid:
            if b[0] not in ("v","z","s","+","*") or labels(b)&scope:
                return None
            if env.setdefault(a[1],b)!=b:
                return None
        else:
            if a[0]!=b[0]:
                return None
            if a[0] in ("q","v") and a[1]!=b[1]:
                return None
            scope=scope|{a[1]} if a[0]=="q" else scope
            todo.extend((x,y,scope) for x,y in zip(a[1:],b[1:]) if isinstance(x,tuple))
    return {x:t for x,t in env.items() if t!=q.Var(x)}

def materialize(rows,i,target,rigid):
    current=rows[i][1]
    env=match(current,target,rigid)
    assert env is not None
    first=1+max(labels(current)|labels(target)|rigid)
    moves=[(x,q.Var(first+j)) for j,x in enumerate(env)]
    moves.extend((first+j,t) for j,t in enumerate(env.values()))
    for x,t in moves:
        prefix=q.All(x,current)
        now=replace(current,{x:t})
        term=q.tokens(t)
        rows.append((10,prefix,[i,x]))
        rows.append((4,q.Imp(prefix,now),[len(term),*term]))
        rows.append((9,now,[len(rows)-1,len(rows)-2]))
        i=len(rows)-1
        current=now
    assert current==target
    return i

def search(bank,goal):
    bank=list(dict.fromkeys([*bank,goal]))
    rigid={0,1,2,3}
    for t in bank:
        todo=[t]
        while todo:
            a=todo.pop()
            if a[0]=="q":
                rigid.add(a[1])
            todo.extend(x for x in a[1:] if isinstance(x,tuple))
    rows=[]
    active={}
    def find(target):
        return next((i for a,i in active.items() if match(a,target,rigid) is not None),None)
    def add(row):
        rows.append(row)
        active[row[1]]=len(rows)-1
    while True:
        n=len(active)
        for a in bank:
            if a in active:
                continue
            ax=project(q.tokens(a))
            if ax is not None:
                add((ax[0],a,ax[1]))
                continue
            i=find(a)
            if i is not None:
                active[a]=materialize(rows,i,a,rigid)
                continue
            if a[0]=="q":
                i=find(a[2])
                if i is not None:
                    add((10,a,[materialize(rows,i,a[2],rigid),a[1]]))
                    continue
            for major in bank:
                if major[0]!="i" or major[2]!=a:
                    continue
                i,j=find(major),find(major[1])
                if i is not None and j is not None:
                    a1=materialize(rows,i,major,rigid)
                    a2=materialize(rows,j,major[1],rigid)
                    add((9,a,[a1,a2]))
                    break
        if goal in active:
            return rows[:active[goal]+1]
        if len(active)==n:
            return None

def check():
    import json
    from pathlib import Path
    X,Y=q.Var(4),q.Var(5)
    P=q.Eq(X,Y)
    template=q.Imp(P,q.Imp(q.F,P))
    # A theorem far below a quantifier, with two simultaneous overlapping terms.
    target=replace(template,{4:q.Add(Y,X),5:q.Succ(X)})
    rows=[(0,template,[])]
    materialize(rows,0,target,{0,1,2,3})
    q.check_fields(q.proof_fields(rows),require_refutation=False)
    assert match(q.All(0,q.Eq(X,Y)),q.All(0,q.Eq(q.Var(0),Y)),{0,1,2,3}) is None
    # MP at the bank boundary uses a non-axiom specialization of a proven theorem.
    reflex=q.Eq(X,X)
    universal=q.EQ_AXIOMS[0]
    ui=q.Imp(universal,reflex)
    t=q.Add(Y,q.Succ(Y))
    desired=q.Eq(t,t)
    bank=[universal,ui,reflex,desired]
    proof=search(bank,desired)
    q.check_fields(q.proof_fields(proof),require_refutation=False)
    record={"substitution_rows":len(rows),"substitution_bits":q.encode_fields(q.proof_fields(rows)).bit_length(),
            "search_rows":len(proof),"search_bits":q.encode_fields(q.proof_fields(proof)).bit_length(),
            "negative_capture_checked":True,"target_states":183,"full_B_coverage":False}
    Path(__file__).with_name("bank-receipt.json").write_text(json.dumps(record,indent=2)+"\n")
    print(record)
if __name__=="__main__":
    check()

