"""Running-sum elementary-function algebra candidate.

Uses the primary-source characterization: proper subtraction, successor,
projections, composition, bounded sum and2^x generate elementary functions.
Full derivation-level EFA comparison remains open. Source-only candidate.
"""
from efa_algebra import C,P,BR as SUM,I,B,T,D,Z,S,L,R,ADD,pair,unpair,seq,unseq
SUB,EXP=17,21
E=lambda a,b:2*pair(a,b)+1
Imp=lambda a,b:2*pair(a,b)
TARGET=E(Z,C(S,Z))


def equation(i,a,b,c):
    if i==0:return C(C(a,b),c),C(a,C(b,c))
    if i==1:return C(a,I),a
    if i==2:return C(Z,a),Z
    if i==3:return C(L,P(a,b)),a
    if i==4:return C(R,P(a,b)),b
    if i==5:return P(C(L,a),C(R,a)),a
    if i==6:return C(SUM(a,b),B),a
    if i==7:return C(SUM(a,b),T),C(ADD,P(SUM(a,b),b))
    if i==8:return C(ADD,P(I,Z)),I
    if i==9:return C(ADD,P(L,C(S,R))),C(S,ADD)
    if i==10:return C(SUB,P(I,Z)),I
    if i==11:return C(SUB,P(Z,I)),Z
    if i==12:return C(SUB,P(C(S,L),C(S,R))),SUB
    if i==13:return C(EXP,Z),C(S,Z)
    if i==14:return C(EXP,S),C(ADD,P(EXP,EXP))
    return None


def axiom(i,a=0,b=0,c=0):
    if i<15:
        x,y=equation(i,a,b,c)
        return E(x,y)
    if i==15:return Imp(E(c,a),Imp(E(c,b),E(a,b)))
    if i==16:return Imp(E(a,b),E(C(a,c),C(b,c)))
    if i==17:return Imp(E(a,b),E(C(c,a),C(c,b)))
    if i==18:return Imp(E(C(L,a),C(L,b)),Imp(E(C(R,a),C(R,b)),E(a,b)))
    if i==19:return Imp(E(C(a,B),C(b,B)),Imp(E(C(a,T),C(c,D(a))),Imp(E(C(c,D(b)),C(b,T)),E(a,b))))
    return None


def check_steps(rows):
    out=[]
    for row in rows:
        if not row or any(not isinstance(x,int) or x<0 for x in row):return None
        value=None
        if row[0]==0 and len(row)==5:value=axiom(*row[1:])
        elif row[0]==1 and len(row)==3 and row[1]<len(out) and row[2]<len(out):
            major,minor=out[row[1]],out[row[2]]
            if major%2==0:
                a,value=unpair(major//2)
                if a!=minor:value=None
        if value is None:return None
        out.append(value)
    return out[-1] if out else None


def check_code(n):
    rows=unseq(n)
    return None if rows is None else check_steps([unseq(row) for row in rows])


def search(limit=None):
    n=0
    while limit is None or n<limit:
        if check_code(n)==TARGET:return n
        n+=1
    return None
