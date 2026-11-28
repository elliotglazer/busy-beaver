"""Fold the covered physical controls of a verified native ZF192 splice."""
from collections import defaultdict
from pathlib import Path
import random
from build import I, DEC, halt

def live_arms(t,windows,steps):
    marks=set(windows)
    q=h=0;tape=set()
    for _ in range(steps):
        b=int(h in tape);marks.add((q,b))
        w,dr,q=t[q,b]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=dr
    assert q==157 and h==-121
    # All register selectors, the entire unbounded register body, and both
    # variable-length padding scans are retained on both bits.
    kernel=set(I+DEC+[79,96,111,118,124,125,134,117,129])
    marks|={(q,b) for q in kernel for b in (0,1)}
    return marks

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
