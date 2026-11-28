"""Bind an ordinary upper bound to an explicit, duration-funded event log."""
from b_detector_bank import *
# Named input variables are translated to de Bruijn syntax only at the end.
def op(tag,*x):return (tag,*x)
def ae(x,y):return op('eq',x,y)
def al(x,y):return op('le',x,y)
def succ(x):return op('s',x)
def plus(x,y):return op('+',x,y)
def times(x,y):return op('*',x,y)
def less(x,y):return al(succ(x),y)
def no(x):return op('not',x)
def imp(x,y):return op('imp',x,y)
def both(*xs):
    q=xs[-1]
    for x in xs[-2::-1]:q=op('and',x,q)
    return q
def every(x,F):return op('all',x,F)
def some(x,F):return op('ex',x,F)
def cell(i,field):return op('field',i,field)
q=lambda i:cell(i,0); head=lambda i:cell(i,1); read=lambda i:cell(i,2)
write=lambda i:cell(i,3); direction=lambda i:cell(i,4)
def inrange(i,f):return every(i,imp(less(i,'t'),f))
def formula():
    i,j,v='i','j','v'
    move=both(imp(ae(direction(i),1),ae(head(succ(i)),succ(head(i)))),
              imp(ae(direction(i),0),ae(succ(head(succ(i))),head(i))))
    last1=some(j,both(less(j,i),ae(head(j),head(i)),ae(write(j),1),
        every(v,imp(both(less(j,v),less(v,i)),no(ae(head(v),head(i)))))))
    legal=inrange(i,both(less(q(i),100000),al(read(i),1),al(write(i),1),al(direction(i),1),
                          move,op('iff',ae(read(i),1),last1)))
    unique=inrange(i,inrange(j,imp(both(ae(q(i),q(j)),ae(read(i),read(j))),
           both(ae(write(i),write(j)),ae(direction(i),direction(j)),ae(q(succ(i)),q(succ(j)))))))
    path=both(less(0,'t'),al('t',op('length','u')),ae(q(0),0),ae(head(0),'t'),
              ae(q('t'),100000),legal,unique)
    out=imp(path,al('t','K'))
    for z in reversed(['u','b','c','t']):out=every(z,out)
    return out

def expand_fields(f):
    serial=[0]
    def fresh(prefix):
        serial[0]+=1
        return prefix+str(serial[0])
    def tm(t,bounds):
        if not isinstance(t,tuple):return t
        if t[0]!='field':return op(t[0],*(tm(v,bounds) for v in t[1:]))
        i,h=tm(t[1],bounds),t[2]
        val,z=fresh('rem'),fresh('quot')
        mod=succ(times(succ(plus(times(5,i),h)),'c'))
        guard=both(less(val,mod),some(z,ae('b',plus(times(z,mod),val))))
        bounds.append((val,guard))
        return val
    def fm(t):
        tag=t[0]
        if tag in ('all','ex'):return op(tag,t[1],fm(t[2]))
        if tag in ('eq','le'):
            bounds=[]
            out=op(tag,tm(t[1],bounds),tm(t[2],bounds ))
            for val,guard in reversed(bounds):out=some(val,both(guard,out))
            return out
        return op(tag,*(fm(v) for v in t[1:]))
    return fm(f)

def code(t,env=()):
    if type(t)is int:return binconst(t)
    if isinstance(t,str):
        if t=='K':return 'k'
        return v(env.index(t))
    tag=t[0]
    if tag=='all':return All(code(t[2],(t[1],*env)))
    if tag=='ex':return m.ex(code(t[2],(t[1],*env)))
    H={'+':A,'*':M,'s':S,'eq':E,'le':Le,'length':Len,'not':Not,'and':And,'imp':I,'iff':Iff}
    return H[tag](*(code(x,env) for x in t[1:]))

UPPER=code(expand_fields(formula()))
m.rule('authenticated-upper-and-delay',Out(),Rows(P(UPPER,'xs')),Num('k'))
def tok(t,out):
    if isinstance(t,m.Pair):
        out.append(1);tok(t.l,out);tok(t.r,out)
    else:out.append(t)
    return out
def export():
    out={'rules':[{'name':n,'head':tok(h,[]),'premises':[tok(p,[])for p in ps]}
                  for n,h,ps in m.rules],'goal':tok(Out(),[])}
    data=(json.dumps(out,separators=(',',':'))+'\n').encode()
    dest=HERE/'b_detector_horn.json'
    if dest.exists():assert dest.read_bytes()==data
    else:dest.write_bytes(data)
    print(json.dumps({'rules':len(out['rules']),'literal_upper_tokens':len(tok(UPPER,[])),
        'unary_bound_occurrences':tok(UPPER,[]).count('k'),'image_bytes':len(data),
        'source_sha256':hashlib.sha256(data).hexdigest()}))
if __name__=='__main__':export()
