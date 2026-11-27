"""Ordinary H_Q proof-producing test implementation on finite fixture ASTs."""
from projection import q

def free(x,f):
    tag=f[0]
    if tag=="v": return f[1]==x
    if tag=="q": return f[1]!=x and free(x,f[2])
    return any(free(x,c) for c in f[1:] if isinstance(c,tuple))

def erase(f):
    if f[0]=="i": return q.Imp(erase(f[1]),erase(f[2]))
    if f[0]=="q":
        a=erase(f[2])
        return q.All(f[1],a) if free(f[1],a) else a
    return f

def transform(rows):
    out=[]
    mapped=[]
    def row(rule,f,ann=()):
        out.append((rule,f,list(ann)))
        return len(out)-1
    def mp(i,j):
        major=out[i][1]
        assert major[0]=="i" and major[1]==out[j][1]
        return row(9,major[2],(i,j))
    def ident(a):
        h=q.Imp(a,a)
        k1=row(0,q.Imp(a,q.Imp(h,a)))
        k2=row(0,q.Imp(a,h))
        s=row(1,q.Imp(out[k1][1],q.Imp(out[k2][1],h)))
        return mp(mp(s,k1),k2)
    # A local combinatory expression consists of global theorem references,
    # two typed assumptions, or applications. Abstract each assumption with SK.
    def ref(i): return ("r",out[i][1],i)
    def app(a,b):
        assert a[1][1]==b[1]
        return ("a",a[1][2],a,b)
    def abstract(h,e):
        z=h[1]
        if e==h: return ref(ident(z))
        if e[0]!="a":
            k=ref(row(0,q.Imp(e[1],q.Imp(z,e[1]))))
            return app(k,e)
        a,b=e[2],e[3]
        aa,bb=abstract(h,a),abstract(h,b)
        s=ref(row(1,q.Imp(aa[1],q.Imp(bb[1],q.Imp(z,e[1])))))
        return app(app(s,aa),bb)
    def compile_closed(e):
        if e[0]=="r": return e[2]
        assert e[0]=="a"
        return mp(compile_closed(e[2]),compile_closed(e[3]))
    for rule,f,ann in rows:
        g=erase(f)
        if rule in (0,1,2,3,7,8): i=row(rule,g,ann)
        elif rule==6: i=ident(g[1])
        elif rule==9: i=mp(mapped[ann[0]],mapped[ann[1]])
        elif rule==10:
            j=mapped[ann[0]]
            i=row(10,g,(j,ann[1])) if free(ann[1],f[2]) else j
        elif rule==4:
            i=row(4,g,ann) if free(f[1][1],f[1][2]) else ident(g[1])
        else:
            x=f[1][1]
            a,b=(erase(c) for c in f[1][2][1:])
            if not free(x,a) and not free(x,b): i=ident(q.Imp(a,b))
            else:
                p,u,v=g[1],g[2][1],g[2][2]
                X,Y=q.All(x,a),q.All(x,b)
                r=ref(row(5,q.Imp(p,q.Imp(X,Y))))
                inj=ref(ident(X) if X==u else row(6,q.Imp(u,X)))
                elim=ref(ident(Y) if Y==v else row(4,q.Imp(Y,v),(1,1)))
                hp,hu=("h",p,0),("h",u,1)
                body=app(elim,app(app(r,hp),app(inj,hu)))
                i=compile_closed(abstract(hp,abstract(hu,body)))
        assert out[i][1]==g
        mapped.append(i)
    # A vacuous final GEN can map to a nonfinal row. Copy its theorem via identity.
    if mapped[-1]!=len(out)-1: mp(ident(out[mapped[-1]][1]),mapped[-1])
    return out
