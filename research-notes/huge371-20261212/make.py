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
def full_sentence(order=(0,1,2,3,4)):
    M,E,Q,A,some,no,either,both=r.M,r.E,r.A,r.each,r.some,r.no,r.either,r.both
    compatible=either(E('u','v'),A('z','u',no(M('z','v'))))
    choice=Q('a',r.ex('c',Q('u',r.iff(M('u','c'),both(M('u','a'),A('v','c',compatible))))))
    edge=some('p','R',both(M('t','p'),M('i','p')))
    cover=A('t','a',some('i','s',edge))
    fiber=some('i','X',some('b','F',A('t','b',edge)))
    capacity=no(Q('R',r.I(cover,fiber)))
    seeds=A('a','F',A('s','a',both(no(M('s','X')),capacity)))
    linked=A('a','F',A('b','F',some('s','a',M('s','b'))))
    fine=A('i','X',some('b','F',A('t','b',M('i','t'))))
    admissible=A('t','a',some('i','t',edge))
    fiber=some('i','X',some('b','F',A('t','b',edge)))
    homogeneous=A('a','F',Q('R',r.I(admissible,fiber)))
    parts=[r.ex('i',M('i','X')),seeds,linked,fine,homogeneous]
    assert sorted(order)==list(range(5))
    body=parts[order[0]]
    for j in order[1:]:body=both(body,parts[j])
    return both(choice,r.ex('X',r.ex('F',body)))
plain=full_sentence()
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
            'diagonalAtomsAllZeroZero':True, 'falsityOccurrences':sentinels}
checker.check_formula = check_truth

COUNT=371
DIGEST='1d4f825bb4f00a749962ec5cbada45e1c339e39bba9abd031dba2fed4b89e0e9'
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
