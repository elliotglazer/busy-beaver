"""Reference bidirectional translator. Its recursive host AST is for bounded fixtures."""
from horn import *
BY_NAME={name:i for i,(name,_,_) in enumerate(RULES)}

def leaf_num(a):
    n=0;place=1
    while isinstance(a,tuple) and len(a)==2 and a[0] in ("L","R"):
        n+=place*(1 if a[0]=="L" else 2)
        place*=2
        a=a[1]
    return n

def term(a):
    tag=a[0] if isinstance(a,tuple) and a else None
    if tag=="V":return q.Var(leaf_num(a[1]))
    if tag=="S":return q.Succ(term(a[1]))
    if tag in ("A","M"):return (q.Add if tag=="A" else q.Mul)(term(a[1]),term(a[2]))
    return q.Z

def form(a):
    tag=a[0] if isinstance(a,tuple) and a else None
    if tag=="E":return q.Eq(term(a[1]),term(a[2]))
    if tag=="I":return q.Imp(form(a[1]),form(a[2]))
    if tag=="Q":return q.All(leaf_num(a[1]),form(a[2]))
    return q.F

def extract(cert):
    assert check(cert,False)
    rows=[];idx={}
    for j,(r,con,refs) in enumerate(cert):
        if con[0]!="Th":continue
        name=RULES[r][0]
        if name.startswith("EQ"):
            rule,ann=7,[int(name[2:])]
        elif name.startswith("Q") and name[1:].isdigit():
            rule,ann=8,[int(name[1:])]
        else:
            rule=q.RULE_NAMES.index(name)
            if name=="UI":
                ts=q.tokens(term(cert[refs[0]][1][2]))
                ann=[len(ts),*ts]
            elif name=="MP":ann=[idx[i] for i in refs]
            elif name=="GEN":ann=[idx[refs[0]],leaf_num(con[1][1])]
            else:ann=[]
        idx[j]=len(rows)
        rows.append((rule,form(con[1]),ann))
    return rows

def free(a,x):
    if a[0]=="V":return a[1]==x
    if a[0]=="Q":return a[1]!=x and free(a[2],x)
    return any(free(b,x) for b in a[1:])

def compile_rows(rows):
    q.check_fields(q.proof_fields(rows),require_refutation=False)
    cert=[];cache={};old=[]
    def put(name,J,refs=(),memo=True):
        if memo and J in cache:return cache[J]
        r=BY_NAME[name]
        assert matches(RULES[r],J,[cert[i][1] for i in refs])
        k=len(cert);cert.append((r,J,list(refs)));cache[J]=k
        return k
    def neq(x,y):
        if x[0]==y[0]:
            assert x!=y
            return put("neq-"+x[0],Ne(x,y),(neq(x[1],y[1]),))
        return put("neq-"+x[0]+y[0],Ne(x,y))
    def nt(x,a):
        tag=a[0];ref=[]
        if tag=="V":ref=[neq(x,a[1])]
        elif tag!="Z":ref=[nt(x,t0) for t0 in a[1:]]
        return put("nt-"+tag,NT(x,a),ref)
    def nf(x,a):
        tag=a[0];ref=[]
        if tag=="Q":
            if a[1]==x:tag="block"
            else:tag="desc";ref=[nf(x,a[2])]
        elif tag=="I":ref=[nf(x,f0) for f0 in a[1:]]
        elif tag=="E":ref=[nt(x,t0) for t0 in a[1:]]
        return put("nf-"+tag,NF(x,a),ref)
    def st(x,v,a,b):
        if a==V(x):return put("st-hit",ST(x,v,a,b))
        if not free(a,x):return put("st-vac",ST(x,v,a,b),[nt(x,a)])
        return put("st-"+a[0],ST(x,v,a,b),[st(x,v,l,r) for l,r in zip(a[1:],b[1:])])
    def sf(x,v,a,b):
        if not free(a,x):return put("sf-vac",SF(x,v,a,b),[nf(x,a)])
        if a[0]=="Q":
            ref=[neq(x,a[1]),nt(a[1],v),sf(x,v,a[2],b[2])]
        else:
            sub=st if a[0]=="E" else sf
            ref=[sub(x,v,l,r) for l,r in zip(a[1:],b[1:])]
        return put("sf-"+a[0],SF(x,v,a,b),ref)
    for rule,f,ann in rows:
        o=obj(f);ref=[];name=q.RULE_NAMES[rule]
        if rule==4:
            # Source annotation term fields are parsed as the actual ordinary tree.
            ar=q.Arena(ann);j=ar.parse(1,len(ann),"t")
            ts={}
            for k,node in enumerate(ar.nodes):
                tag={"z":"Z","v":"V","s":"S","+":"A","*":"M"}[node.tag]
                ch=[num(node.label)] if node.tag=="v" else [ts[c] for c in node.children]
                ts[k]=t(tag,*ch)
            ref=[sf(o[1][1],ts[j],o[1][2],o[2])]
        elif rule==6:ref=[nf(o[2][1],o[1])]
        elif rule in (7,8):name+=str(ann[0])
        elif rule==9:ref=[old[i] for i in ann]
        elif rule==10:ref=[old[ann[0]]]
        old.append(put(name,Th(o),ref,False))
    return cert
