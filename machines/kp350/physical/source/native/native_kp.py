"""Compile the bounded KP axiom checker into the numerical Chang register machine."""
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
notes = here.parents[1] / "busy-beaver-release" / "research-notes"
sys.path.insert(0, str(notes / "z-native-k-20261128"))
from context import I, Q, M, E, N, W, ex, eqv, bundle, assemble, symbolic, replay, blank, export, digest, live_arms, fold
from replay_winner import squares, startup, read_table
from ports import bind, mapped, paths, pieces, removed, S
from intake import ops
import build as backend

allow_literal_zero_field = False
fresh_offset = 5

def eq(i, j):
    return E(i, I(1, j))

def bounded(a):
    return E(a, 1)

def heads(e):
    a, h, d = "A", "H", "D"
    return [I(M(h,d),I(e(h,a),M(a,d))), I(e(h,d),I(M(a,h),M(a,d))),
            ex(d,e(h,d)), I(Q(d,a),I(Q(d,I(a,h)),Q(d,h)))]

def axiom():
    a,h,d="A","H","D"
    x,y,dom=1,2,3
    out=("+",a,fresh_offset)
    allin=lambda i,j,r: Q(i,I(M(i,j),r))
    existsin=lambda i,j,r: N(allin(i,j,N(r)))
    sym=I(eq(h,d),eq(d,h))
    reflexive=eq(h,h)
    congruence=I(eq(h,d),I(eq(h,a),eq(d,a)))
    vac1=I(eq(h,d),Q(a,eq(h,d)))
    vac2=I(M(h,d),Q(a,M(h,d)))
    # An equality-tagged boundedness atom is nullary under the extended decoding.
    vac_b=I(bounded(h),Q(d,bounded(h)))
    membership_b=bounded(M(h,d))
    equality_b=bounded(eq(h,d))
    pair_b=I(bounded(h),I(bounded(d),bounded(I(h,d))))
    quant_b=I(bounded(a),bounded(allin(h,d,a)))

    ext=I(Q(3,eqv(M(3,1),M(3,2))),eq(1,2))
    infinity=ex(dom,Q(x,existsin(y,dom,I(M(x,dom),M(x,y)))))
    union=ex(3,allin(1,2,allin(2,1,M(2,3))))

    total=allin(x,dom,N(Q(y,a)))
    cover=allin(x,dom,N(allin(y,out,a)))
    back=allin(y,out,N(allin(x,dom,a)))
    collection=I(bounded(a),I(total,N(Q(out,I(cover,N(back))))))
    premise=allin(out,x,Q(x,I(eq(x,out),a)))
    induction=I(Q(x,I(premise,a)),Q(x,a))
    return bundle([vac1,vac2,sym,reflexive,congruence,vac_b,membership_b,equality_b,
                   pair_b,quant_b,ext,infinity,union,collection,induction])

def cut(first, last, original, word, layout):
    backend.table=original
    backend.lo=mapped(bind[first][1])
    backend.hi=mapped(bind[last][2])
    backend.prefixes=pieces(backend.lo,backend.hi)
    # Allocate each transplant's synthetic states outside the preceding machine.
    seed=max(192, max(q for q,b in original)) + 1
    import inspect
    routine=inspect.getsource(backend.build).replace("oldroot=193", "oldroot="+str(seed))
    routine=routine.replace("seed=194", "seed="+str(seed+1))
    if allow_literal_zero_field:
        old="assert arg=='incT' or arg.startswith('copy')"
        assert old in routine
        routine=routine.replace(old,"assert arg in ('incT','cons') or arg.startswith('copy')")
    scope=dict(backend.__dict__)
    exec(routine,scope)
    t,events=scope["build"](word,layout)
    section=tuple(backend.prefixes)
    belongs=lambda p:any(p.startswith(pref) for pref in section)
    first_addr=min(p for p in events if belongs(p))
    return t,events,belongs,(paths[backend.lo],first_addr)

def compile_two(layout):
    original=dict(donor_table)
    legacy=[z for t in heads(E) for z in assemble(t)]
    assert legacy==ops[75:164],"source slice for the four logical heads"
    for form in heads(eq)+[gate]:
        symbolic(assemble(form),form)
    changed=[z for f in heads(eq) for z in assemble(f)]
    first,events1,belongs1,start1=cut(75,163,original,changed,layout)
    second,events2,belongs2,start2=cut(164,304,first,gateword,layout)
    replace=dict([start1,start2])
    # Native roots of both segments are disjoint. The guard/control graph remains in place.
    allrows={p:row for p,row in events2.items() if not belongs1(p)}
    allrows.update({p:row for p,row in events1.items() if belongs1(p)})
    final={p:(inst,[replace.get(n,n) for n in goals]) for p,(inst,goals) in allrows.items()}
    return second,final,len(changed)

donor_table=dict(backend.table)
gate=axiom()
gateword=assemble(gate)

if __name__=="__main__":
    print("gate operations",len(gateword),flush=True)
    best=100000
    for layout in [int(x) for x in sys.argv[1:]] or list(range(6)):
        try:
            raw,events,logic_ops=compile_two(layout)
            n,arms=replay(raw,events)
            boot=blank(raw)
            mask=live_arms(raw,arms,boot)
            for s in range(5):
                table,proj=fold(raw,mask,s)
                states=len(table.splitlines())//2
                if states>=best:continue
                final=read_table(table,states)
                squares(raw,final,proj,mask)
                q,head,tape=startup(raw,boot)
                assert startup(final,boot)==(proj[q],head,tape)
                bad=dict(final)
                w,m,dst=bad[0,0]
                bad[0,0]=1-w,m,dst
                try:squares(raw,bad,proj,mask)
                except AssertionError:pass
                else:raise AssertionError("wrong write accepted")
                best=states
                receipt=dict(states=states,sha256=digest(table),layout=layout,seed=s,
                    covered=len(mask),windows=n,boot=boot,gateOperations=len(gateword),
                    logicalOperations=logic_ops,sites=len(events),raw=export(raw)[1])
                (here/"candidate.tm").write_bytes(table)
                for filename, data in [("receipt",receipt),("program",{"gate":gate,"word":gateword,"heads":heads(eq)}),
                        ("projection",{"projection":proj,"rows":sorted(mask)})]:
                    (here/(filename+".json")).write_text(json.dumps(data,separators=(",",":"))+"\n")
                print(receipt,flush=True)
        except (RuntimeError, ValueError, AssertionError, StopIteration, IndexError) as err:
            print(layout,type(err).__name__,str(err)[:220],flush=True)
    if best==100000:raise SystemExit("no accepted layout")

