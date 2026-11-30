"""Emit the rank/chain-choice sentence using the 451 machine's native operations."""
from formula import *
# Symbolic FO syntax. Environmental names identify only live occurrences.
def M(i,j):return ('mem',i,j)
def E(i,j):return ('eq',i,j)
def V(f,x,y):return ('val',f,x,y)
def I(x,y):return ('imp',x,y)
BOT=('bot',)
def no(x):return I(x,BOT)
def both(x,y):return no(I(x,no(y)))
def conj(*z):return z[0] if len(z)==1 else both(z[0],conj(*z[1:]))
def either(x,y):return I(no(x),y)
def iff(x,y):return both(I(x,y),I(y,x))
def A(v,p):return ('all',v,p)
def ex(v,p):return no(A(v,no(p)))
def each(v,s,p):return A(v,I(M(v,s),p))
def some(v,s,p):return ex(v,both(M(v,s),p))
def subset(x,y):return each('sub',x,M('sub',y))
def comparable(x,y):return either(subset(x,y),subset(y,x))
def power(x,y):return A('subj',iff(M('subj',y),subset('subj',x)))
def trans(x):return each('tm',x,subset('tm',x))
def ordinal(x):return both(trans(x),each('om',x,trans('om')))
def cap_ord(L,v):return A('ord',iff(M('ord',L),both(M('ord',v),ordinal('ord'))))
def levels(h):return each('l',h,A('x',iff(M('x','l'),some('b',h,both(M('b','l'),subset('x','b'))))))
def limit(L):return both(ex('some',M('some',L)),each('a',L,some('b',L,M('a','b'))))
def small(C,b):
    # A relation for which each member has a singleton fiber at some index.
    # The least such index embeds C in b, and an injection supplies the fibers.
    return ex('f',each('x',C,some('i',b,both(V('f','i','x'),each('y',C,I(V('f','i','y'),E('y','x')))))))
def dc(L):
    chain=each('y','C',each('z','C',comparable('y','z')))
    upper=each('y','C',subset('y','x'))
    covered=each('i',L,I(M('i','x'),some('y','C',M('i','y'))))
    return A('A',ex('C',conj(subset('C','A'),chain,each('x','A',I(upper,covered)))))
def rank(d):
    return ex('v',ex('h',both(both(M('v','h'),levels('h')),
        both(ex('w',both(power('v','w'),power('w',d))),
             ex('L',conj(cap_ord('L','v'),limit('L'),dc('L')))))))
# Abstract node whose concrete code is an extracted sequence from the actual
# Berkeley machine. Associates names a,d with its known free variable labels.
DONOR=('native_body','a','d')
# The literal body looks for a point in a moved by j. Take a itself
# as the second predecessor level, where the critical point lies in
# the model obtained from the ordinary I0 witness.
def level_cap(d,v):
    level=ex('h',both(M(d,'h'),levels('h')))
    predecessors=some('w',d,conj(M(v,'w'),each('x',d,subset('x','w')),
                                 each('x','w',subset('x',v))))
    return conj(level,predecessors,dc(v))
TARGET=ex('d',ex('a',both(level_cap('d','a'),DONOR)))
presentation=os.environ.get('RANK_PRESENTATION','rank')
if presentation=='powerset':
    TARGET=ex('d',ex('a',both(conj(ordinal('a'),ex('w',both(power('a','w'),power('w','d'))),dc('a')),DONOR)))
elif presentation in ('double','transitive'):
    double=A('x',iff(M('x','d'),each('y','x',subset('y','a'))))
    shape=ordinal('a') if presentation=='double' else M('a','d')
    TARGET=ex('d',ex('a',both(conj(shape,double,dc('a')),DONOR)))
elif presentation!='rank':raise ValueError(presentation)

def free(t):
    op,*args=t
    if op=='bot':return set()
    if op in ('mem','eq','val','native_body'):return set(args)
    if op=='all':return free(args[1])-{args[0]}
    return free(args[0])|free(args[1])
def emit(t,env,ops):
    k,*args=t
    def numeral(i):
        ops.append('one' if i%2 else 'push')
        ops.extend(['two']*(i//2))
    if k=='native_body':
        assert tuple(env[x] for x in args)==(0,1)
        ops.extend(flatten(tree((155,1,0)))[79:730]);return
    if k=='bot':ops.append('one');return
    if k=='all':
        v,body=args
        live={env[x] for x in free(body)-{v}}
        if v in ('a','d') and has_native(body):
            num=1 if v=='d' else 0;assert num not in live
        else:
            # The fixed literal value routine binds 6, 7, 8. Reserve them for it.
            num=next(i for i in range(256) if i not in (6,7,8) and i not in live)
        numeral(num);emit(body,{**env,v:num},ops);ops.extend(['imp','two']);return
    if k=='val':
        g,x,y=[env[v] for v in args]
        assert not ({g,x,y}&{6,7,8})
        ops.extend(['i4']*g+['i5']*x+['i3']*y+['value']);return
    if k in ('mem','eq'):
        i,j=[env[v] for v in args];# Small atom codes are cheaper to print literally.
        code=2*(i+j)*(i+j+1)+4*j+(1 if k=='mem' else 3)
        if 1+code//2 < 1+i//2+1+j//2+2+(k=='eq'):numeral(code);return
        numeral(i);numeral(j);ops.extend(['imp','i1'])
        if k=='eq':ops.append('two')
        return
    assert k=='imp';emit(args[0],env,ops);emit(args[1],env,ops);ops.append('imp')
@functools.cache
def has_native(t):
    return t[0]=='native_body' or any(has_native(x) for x in t[1:] if isinstance(x,tuple))
def program():
    donor=flatten(tree((155,1,0)));ops=list(donor[:50])
    st,base,_=replay(donor[79:730]);assert len(st)==1
    emit(TARGET,{},ops);st,out,_=replay(ops)
    original,_,_=replay(donor)
    assert len(st)==2 and st[1].term==original[1].term
    return ops
if __name__=='__main__':
    assert not free(TARGET);ops=program();print(len(ops),Counter(ops))

