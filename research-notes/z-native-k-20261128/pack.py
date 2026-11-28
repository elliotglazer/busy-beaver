"""Compatible-state folding extended from the pinned Z352 covered.py."""
from context import *
from build import halt
import random
def fold(t,mask,seed):
    states=sorted({0}|{q for q,b in mask}|{t[q,b][2] for q,b in mask}-{halt})
    groups={q:q for q in states}
    rows={q:{b:t[q,b] for b in (0,1) if (q,b) in mask} for q in states}
    def rep(q):
        while q in groups and groups[q]!=q:q=groups[q]
        return q
    def merge(q,p):
        changes=[];saved={};agenda=[(q,p)]
        while agenda:
            x,y=agenda.pop();x,y=rep(x),rep(y)
            if x==y:continue
            if x==halt or y==halt:break
            if x>y:x,y=y,x
            a=rows[x];b=rows[y]
            if any(a[i][:2]!=b[i][:2] for i in a.keys()&b.keys()):break
            changes.append((x,y,a))
            groups[y]=x;rows[x]=a|b
            agenda.extend((a[i][2],b[i][2]) for i in a.keys()&b.keys())
        else:return True
        for x,y,a in reversed(changes):
            groups[y]=y;rows[x]=a
        return False
    rnd=random.Random(seed)
    singles=[x for x in states if len(rows[x])<2]
    targets=list(states);rnd.shuffle(singles);rnd.shuffle(targets)
    for x in singles:
        x=rep(x)
        for y in targets:
            y=rep(y)
            if y!=x and merge(x,y):break
    # Full controls with the same action on both bits can be compatible even
    # before their targets have been identified. Try the forced successor
    # identifications; merge() rolls back every failed attempt.
    order=sorted({rep(q) for q in states})
    rnd.shuffle(order)
    bins={}
    for q in order:
        q=rep(q)
        if len(rows[q])!=2:continue
        key=tuple(rows[q][b][:2] for b in (0,1))
        for y in bins.get(key,[]):
            if rep(y)!=rep(q) and merge(q,y):break
        else:bins.setdefault(key,[]).append(q)
    # Deterministic equivalent suffixes in the remaining complete rows.
    todo=[q for q in states if rep(q)==q]
    while True:
        seen={};n=0
        for q in todo:
            q=rep(q);key=tuple((i,w,d,rep(dst)) for i,(w,d,dst) in sorted(rows[q].items()))
            if key in seen and rep(seen[key])!=q:
                assert merge(q,seen[key]);n+=1
            else:seen[key]=q
        if not n:break
    classes=sorted({rep(q) for q in states})
    ids={q:i for i,q in enumerate(classes)};ids[halt]=len(ids)
    proj={q:ids[rep(q)] for q in states};proj[halt]=len(classes)
    dense={}
    for q,b in mask:
        v,d,n=t[q,b];key=proj[q],b;row=v,d,proj[n]
        assert dense.setdefault(key,row)==row
    assert proj[0]==0
    for i in range(len(classes)):
        for b in (0,1):dense.setdefault((i,b),(b,1,i))
    raw="".join(f"{q} {b} {w} {'R' if m==1 else 'L'} {s}\n" for (q,b),(w,m,s) in sorted(dense.items()))
    return raw.encode('ascii'),proj
