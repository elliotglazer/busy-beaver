"""Compile the pointwise relaxed adjunction matrix on the PA search backend."""
import hashlib
import json
import sys
from itertools import permutations
from pathlib import Path

out = Path(__file__).resolve().parent
sys.path.insert(0, str(out.parent / "z-native-k-20261128"))
from context import I, M, E, Q, N, W, ex, parts, simplify, assemble, symbolic, export
from intake import ops
from multicut import emit
from replay_winner import squares, startup, read_table
from context import replay, blank, fold, live_arms

# Reuse the same address allocator, local window checks and blank-start checks.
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

v1, v2, sym, _ = parts("plain")


def matrix(new, old_bit, same, impl, false):
    return impl(impl(impl(new, old_bit), impl(impl(old_bit, new), same)),
                impl(impl(impl(impl(new, old_bit), old_bit), impl(same, false)), false))


def formula(labels, reverse):
    x, y, z, t = labels
    body = matrix(M(t,z), M(t,x), E(t,y), I, 1)
    gate = ex(z, Q(t,body))
    pair = W(gate,sym) if reverse else W(sym,gate)
    return simplify(N(I(v1,I(v2,N(pair)))))


def main():
    mask = sum(1<<i for i in range(8) if matrix(i&1,i&2,i&4,lambda p,q:not p or q,False))
    assert mask == 233
    layouts = []
    for reverse in (False,True):
        options = sorted((len(assemble(formula(ls,reverse))),ls) for ls in permutations(range(4)))
        for length, labels in options[:2]:
            term = formula(labels,reverse)
            word = assemble(term)
            symbolic(word,term)
            for cut in dict.fromkeys(intervals(word)):
                for seed in (0,1,20000):
                    try:
                        raw,_ = emit(word,[cut],seed,False)
                        lanes = export(raw)[1]
                    except (ValueError, RuntimeError, AssertionError, IndexError, StopIteration):
                        continue
                    layouts.append((lanes,length,labels,reverse,cut,seed))
    for _,length,labels,reverse,cut,seed in sorted(layouts):
        term = formula(labels,reverse)
        word = assemble(term)
        try:
            raw, boundaries = emit(word,[cut],seed)
            count, fold_seed, table, projection, evidence = checked(raw,boundaries,range(4))
        except (ValueError, RuntimeError, AssertionError, IndexError, StopIteration):
            continue
        assert len(table.splitlines()) == 2*count
        receipt = dict(states=count, mask=mask, labels=labels, reverse=reverse, cut=cut,
                       seed=seed, fold_seed=fold_seed, layouts=len(layouts), operations=length,
                       sites=evidence["sites"], startup=evidence["boot"], windows=evidence["domains"],
                       sha256=hashlib.sha256(table).hexdigest())
        (out/"gate233.tm").write_bytes(table)
        (out/"gate233.json").write_text(json.dumps(receipt,indent=2))
        print(receipt)
        return
    raise RuntimeError("No tested layout replayed")


if __name__ == "__main__":
    main()
