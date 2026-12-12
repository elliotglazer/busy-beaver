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
def independent_indices(target,many,flag):
    def read(p,env=()):
        if p[0] in ('mem','eq'): return (p[0],env.index(p[1]),env.index(p[2]))
        if p[0]=='all': return ('all',read(p[2],(p[1],)+env))
        if p[0]=='imp': return ('imp',read(p[1],env),read(p[2],env))
        assert p==('bot',)
        return p
    m=lambda a,b: ('mem',a,b)
    I=lambda a,b: ('imp',a,b)
    no=lambda a:I(a,('bot',))
    both=lambda a,b:no(I(a,no(b)))
    either=lambda a,b:I(no(a),b)
    all_=lambda a:('all',a)
    ex=lambda a:no(all_(no(a)))
    bounded=lambda bound,a:ex(both(m(0,bound),a))
    def rel(a,b):
        if flag & 1: a,b=b,a
        inclusion=all_(I(m(0,a+1),m(0,b+1)))
        strictness=bounded(b+1,no(m(0,a+1))) if flag & 4 else no(('eq',a,b))
        return both(inclusion,strictness)
    if many and flag & 16:
        body=both(no(m(0 if flag & 1 else 1,4)),rel(1,0))
    elif many:
        body=both(no(m(1,4)),both(no(m(0,4)),rel(1,0)))
    elif not many and flag & 32:
        small=0 if flag & 1 else 1
        body=both(bounded(small+1,ex(m(0,1))),rel(1,0))
    else:
        body=both(rel(1,0),bounded(3,both(rel(1,0),bounded(4,rel(1,0)))))
    fail=both(m(0,1),no(m(0,2)))
    good=both(m(0,2),body)
    choice=either(good,fail) if flag & 2 else either(fail,good)
    if flag & 8:
        choice=both(I(m(0,2),body),I(no(m(0,2)),m(0,1)))
    p=ex(all_(either(m(0,1),bounded(1,ex(choice)))))
    assert read(target)==(all_(p) if many else p)


def factored(r, many, variant):
    # An exceptional transitive candidate B can be disregarded. Failure of
    # transitivity supplies x in B and y in x outside B. A good chain supplies
    # x and y in B, and can use the *same two quantifiers*.
    flag=int(variant)
    def strict(a,b):
        if flag & 4:
            return r.both(r.subset(a,b),r.some('u',b,r.no(r.M('u',a))))
        return r.both(r.subset(a,b),r.no(r.E(a,b)))
    def orient(a,b):
        return strict(b,a) if flag & 1 else strict(a,b)
    if many:
        if flag & 16:
            smaller='y' if flag & 1 else 'x'
            body=r.both(r.no(r.M(smaller,'A')),orient('x','y'))
        else:
            body=r.conj(r.no(r.M('x','A')),r.no(r.M('y','A')),orient('x','y'))
    elif flag & 32:
        smaller='y' if flag & 1 else 'x'
        body=r.both(r.some('u',smaller,r.ex('v',r.M('v','u'))),orient('x','y'))
    else:
        body=r.both(orient('x','y'),r.some('z','B',r.both(orient('y','z'),r.some('v','B',orient('z','v')))))
    chain=r.both(r.M('y','B'),body)
    fail=r.both(r.M('y','x'),r.no(r.M('y','B')))
    choice=r.either(chain,fail) if flag & 2 else r.either(fail,chain)
    if flag & 8:
        # Disjoint cases by membership. This is equivalent because chain
        # needs y in B and a transitivity witness needs y outside B.
        choice=r.both(r.I(r.M('y','B'),body),r.I(r.no(r.M('y','B')),r.M('y','x')))
    q=r.some('x','B',r.ex('y',choice))
    p=r.ex('E',r.A('B',r.either(r.M('B','E'),q)))
    return r.A('A',p) if many else p



prior=factored(r, False, 35)
independent_indices(prior, False, 35)
def reorder(p):
    # Compare the witness-level conjuncts after unpacking their fixed definitions.
    bot=r.BOT
    def clauses(t):
        if t[0]=='imp' and t[2]==bot and t[1][0]=='imp' and t[1][2][0]=='imp' and t[1][2][2]==bot:
            return clauses(t[1][1])+clauses(t[1][2][1])
        return [t]
    def boths(a,b):return sorted(clauses(a))==sorted(clauses(b))
    high=r.some('u','y',r.ex('v',r.M('v','u')))
    old=r.conj(r.M('y','B'),high,r.subset('y','x'),r.no(r.E('y','x')))
    new=r.conj(r.M('y','B'),high,r.no(r.E('y','x')),r.subset('y','x'))
    oldfail=r.both(r.M('y','x'),r.no(r.M('y','B')))
    newfail=oldfail
    def wrap(g,b):
        q=r.some('x','B',r.ex('y',r.either(g,b)))
        return r.ex('E',r.A('B',r.either(r.M('B','E'),q)))
    assert wrap(old,oldfail)==p and boths(old,new) and boths(oldfail,newfail)
    return wrap(new,newfail)
plain=reorder(prior)
r.TARGET=checker.TARGET=normalize(plain)
assert not r.free(plain)
assert normal(checker.expect(plain,[],None))==normal(checker.expect(r.TARGET,[],None))
COUNT=309
DIGEST='93d13545aa509351f25633339bdd10ff27db342e19acc6b9830262d2356c93e6'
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
