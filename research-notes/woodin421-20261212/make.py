"""Regenerate and check the binary table from a closed formula and operation layout.
python -B make.py PATH/TO/i0-native PATH/TO/CHANG-REPOSITORY
The output files are generated in the current working directory.
"""
from pathlib import Path
import sys, os, json, inspect, hashlib
SOURCE=Path(__file__).resolve().parent
OUT=Path.cwd()
N=Path(sys.argv[1]).resolve()
os.environ['CHANG_REPO']=str(Path(sys.argv[2]).resolve())
os.environ['RANK_BACKEND']='shared'
sys.path.insert(0,str(N))
import rank as r
import check_formula as checker
from normalize import normalize
from boolean_body import normal
if not __debug__:raise RuntimeError('Run without -O')
def forall(variables,formula):
    for v in reversed(variables.split()):formula=r.A(v,formula)
    return formula
def choice():
    unique = r.A("z", r.I(r.V("f","x","z"),r.E("y","z")))
    return r.A("a", r.ex("f",r.each("x","a", r.each("dummy","x",
            r.some("y","x",r.both(r.V("f","x","y"),unique))))))
def hom(g,h):
    # R is one global directed edge relation, restricted to either carrier.
    # For the existential h-map take its exact graph on the specified domain.
    total = r.each("x",g,r.some("y",h,r.V("map","x","y")))
    preserves = forall("x y v w",r.I(r.V("map","x","v"),r.I(r.V("map","y","w"),
                    r.I(r.V("R","x","y"),r.V("R","v","w")))))
    return r.ex("map",r.both(total,preserves))


def relation_sentence():
    # This relation is transitive on every set in ZF. On ordinals it is <.
    below = r.both(r.no(r.E("j","i")),r.subset("j","i"))
    bound = r.each("x","g",r.subset("x","j"))
    covers = r.each("i","d",r.some("j","d",r.ex("g",
        r.conj(r.no(below),r.V("seq","j","g"),bound))))
    breaks = r.iff(hom("g","h"),r.no(r.subset("j","i")))
    pair = r.some("i","d",r.some("j","d",r.ex("g",r.ex("h",
        r.conj(r.V("seq","i","g"),r.V("seq","j","h"),breaks)))))
    return r.both(choice(),r.ex("d",forall("R seq",r.I(covers,pair))))


plain=relation_sentence()
r.TARGET=checker.TARGET=normalize(plain)
assert not r.free(plain) and normal(checker.expect(plain,[],None))==normal(checker.expect(r.TARGET,[],None))
def program_with_truth():
    donor = r.flatten(r.tree((155,1,0)))
    assert donor[:2] == ('clr4','clr5')
    ops = ['clr4','clr5','push']
    r.emit(r.TARGET, {}, ops)
    stack, result, history = r.replay(ops)
    assert len(stack) == 2 and stack[0].start == -1 and stack[1].term == 0
    assert checker.read(result.term,[]) == checker.expect(r.TARGET,[],None)
    return ops

r.program = program_with_truth
def check_truth(ops):
    assert ops == program_with_truth()
    _, returned, _ = r.replay(ops)
    def count_sentinels(term):
        k, *args = r.tag(term)
        if k == 'val':
            assert not ({6,7,8} & set(args))
            return 0
        if k == 'true' or k == 3:
            return 0
        if k == 1:
            a,b = args
            assert a != b or a == 0
            return int(a == b)
        if k == 2:
            return count_sentinels(args[1])
        assert k == 0
        return sum(map(count_sentinels, args))
    sentinels = count_sentinels(returned.term)
    return {'preservedIncomingTop':True,'firstOutput':'truth (code 0)',
            'extraCheckedByDeBruijn':True,'incomingCleanup':['clr4','clr5'],
            'explicitDiagonalAtomsAllZeroZero':True, 'explicitFalsityOccurrences':sentinels}
checker.check_formula = check_truth

COUNT=421
DIGEST='38ece66874ff17f90fbcb67f43d1235a0075e2fd900e5c1e28f05af78e09938e'
opts,layout0=json.loads((SOURCE/'layout.json').read_text())
history=[]
def labels(v,live):
    choices=[k for k in range(256) if k not in (6,7,8) and k not in live]
    offset=opts[len(history)%len(opts)]
    history.append((v,choices[offset]))
    return choices[offset]
gl=r.__dict__
gl['labels']=labels
src=inspect.getsource(r.emit)
old="num=next(i for i in range(256) if i not in (6,7,8) and i not in live)"
assert src.count(old)==1
exec(src.replace(old,"num=labels(v,live)"),gl)

r.HERE=OUT
sys.argv=['build.py','cached']
builder=(N/'build.py').read_text()
head,tail=builder.split('for mode in modes:')
exec(head)
def minimize(rows,used):
    m={int(q):k for q,k in json.loads((SOURCE/'quotient.json').read_text()).items()}
    assert m[0]==0 and set(m.values())==set(range(COUNT))
    assert all(q in m for q,b in used)
    Q=[[None,None] for _ in range(COUNT)]
    for q,b in sorted(used):
        w,d,t=rows[q][b]
        z=(w,d,m[t] if t>=0 else -1)
        assert Q[m[q]][b] in (None,z)
        Q[m[q]][b]=z
    for q,row in enumerate(Q):
        for b in (0,1):
            if row[b] is None:row[b]=(b,1,q)
    return Q,m
def read(t):
    if t=='N':return nop
    if isinstance(t,str):return slots[t]
    assert len(t)==2
    return seq(*map(read,t))
configured=read(layout0)
shape=lambda mode:[configured]
presentation='replay'
exec('for mode in modes:'+tail)
assert rec['states']==COUNT and rec['sha256']==DIGEST
qrows=[tuple(line.split()) for line in data.decode().splitlines()]
assert len(qrows)==COUNT*2 and sum(int(row[-1])==COUNT for row in qrows)==1
assert all((int(row[0]),int(row[1]))==divmod(i,2) for i,row in enumerate(qrows))
print('verified',COUNT,DIGEST)
