"""Compile the pointed interpolation schema and replay its exact physical table."""
from pathlib import Path
from difflib import SequenceMatcher
import hashlib
import json
import sys

out = Path(__file__).resolve().parent
sys.path.insert(0, str(out.parent / "z-native-k-20261128"))
from context import I, M, Q, E, N, W, simplify, assemble, symbolic, export
from context import replay, blank, fold, live_arms
from multicut import emit
from intake import ops
from replay_winner import squares, startup, read_table
old = ops[164:]
def intervals(word):
    a=0
    while a<min(len(old),len(word)) and old[a]==word[a]:a+=1
    if a and old[a-1]=="push":a-=1
    b,d=len(old),len(word)
    while b>a+1 and d>a+1 and old[b-1]==word[d-1]:b-=1;d-=1
    if old[b-1]=="push" or word[d-1]=="push":b+=1;d+=1
    yield (a,b,a,d)
    yield (a,len(old),a,len(word))
    yield (0,len(old),0,len(word))
def checked(raw,expected,seedlist):
    domains,arms=replay(raw,expected);boot=blank(raw)
    mask=live_arms(raw,arms,boot)
    top=None
    for seed in seedlist:
        tb,pr=fold(raw,mask,seed)
        n=len(tb.splitlines())//2
        if top is None or n<top[0]:top=(n,seed,tb,pr)
    n,seed,tb,pr=top;fin=read_table(tb,n)
    squares(raw,fin,pr,mask)
    head,pos,tape=startup(raw,boot)
    assert startup(fin,boot)==(pr[head],pos,tape)
    return n,seed,tb,pr,dict(domains=domains,boot=boot,covered=len(mask),sites=len(expected),covered_rows=sorted(mask))



def source(mode):
    a,b,p = "H","D","A"
    orig, new = M(a,b), M(p,b)
    point = I(p,new)
    low = I(orig,point)
    if mode=="control":
        high=I(new,p)
    elif mode=="classical":
        high=I(new,I(I(orig,p),p))
    elif mode=="classical2":
        high=I(I(orig,p),I(new,p))
    elif mode=="negative":
        high=I(new,I(N(orig),p))
    elif mode=="negative2":
        high=I(N(orig),I(new,p))
    elif mode=="agree":
        high=I(new,I(p,orig))
        point=I(N(p),new)
    elif mode=="agree2":
        high=I(p,I(new,orig))
        point=I(N(p),new)
    else:
        raise ValueError(mode)
    same, vac = E(a,b), M(a,b)
    core=Q(p,I(Q(b,W(low,high)),N(point)))
    return N(I(I(same,Q(p,same)),I(I(vac,Q(p,vac)),core)))


def pieces(word):
    basic=list(dict.fromkeys(intervals(word)))
    for part in basic:
        yield [part]
    a,b,c,d = basic[0]
    anchors=SequenceMatcher(None,old[a:b],word[c:d],autojunk=False).get_matching_blocks()
    for i,j,n in sorted(anchors,key=lambda anchor:-anchor.size):
        i+=a;j+=c
        while n and (i==a or j==c or old[i-1]=="push" or word[j-1]=="push"):
            i+=1;j+=1;n-=1
        while n and (i+n==b or j+n==d or old[i+n-1]=="push" or word[j+n-1]=="push"):
            n-=1
        if n>=5:
            yield [(a,i,c,j),(i+n,b,j+n,d)]


def main():
    recipes=[]
    for mode in ("classical","classical2","negative","negative2","agree","agree2"):
        t=source(mode)
        word=assemble(t)
        symbolic(word,t)
        for cuts in pieces(word):
            for seed in (0,1,2,4,20000,20001,20008,20016):
                try:
                    raw,_=emit(word,cuts,seed,False)
                    price=export(raw)[1]
                except (ValueError,RuntimeError,AssertionError,IndexError,StopIteration):
                    continue
                recipes.append((price,mode,cuts,seed))
    best=None
    for price,mode,cuts,seed in sorted(recipes)[:48]:
        word=assemble(source(mode))
        try:
            raw,frames=emit(word,cuts,seed)
            count,fold_seed,table,projection,info=checked(raw,frames,range(5))
        except (ValueError,RuntimeError,AssertionError,IndexError,StopIteration):
            continue
        if best is None or count<best:
            best=count
            receipt=dict(count=count,mode=mode,raw=price,cuts=cuts,seed=seed,fold=fold_seed,
                         operations=len(word),layouts=len(recipes),windows=info["domains"],
                         sites=info["sites"],startup=info["boot"],sha256=hashlib.sha256(table).hexdigest())
            (out/"pointed-interpolation.tm").write_bytes(table)
            (out/"pointed-interpolation.json").write_text(json.dumps(receipt,indent=2))
            print(receipt,flush=True)
    assert best


if __name__=="__main__":
    main()
