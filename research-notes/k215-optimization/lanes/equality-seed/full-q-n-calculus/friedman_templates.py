"""Proof-producing fixed Friedman templates, using only K/S and modus ponens.
No external prover and no schematic tautology oracle are used.
"""
from dataclasses import dataclass
from pathlib import Path
from functools import lru_cache
import json

def atom(s):return ('atom',s)
def I(a,b):return ('I',a,b)
A,B,F=map(atom,['A','B','F'])
def J(a):return I(I(a,F),F)

@dataclass(frozen=True)
class Node:
    kind:str
    type:tuple
    args:tuple

def var(n,t):return Node('var',t,(n,))
def K(a,b):return Node('K',I(a,I(b,a)),(a,b))
def S(a,b,c):return Node('S',I(I(a,I(b,c)),I(I(a,b),I(a,c))),(a,b,c))
def app(f,a):
    assert f.type[0]=='I' and f.type[1]==a.type
    return Node('MP',f.type[2],(f,a))

@lru_cache(None)
def occurs(x,t):
    if t.kind=='var':return t==x
    if t.kind=='MP':return occurs(x,t.args[0])or occurs(x,t.args[1])
    return False

def ident(a):return app(app(S(a,I(a,a),a),K(a,I(a,a))),K(a,a))

def abstract(x,t):
    if t==x:return ident(x.type)
    if not occurs(x,t):return app(K(t.type,x.type),t)
    assert t.kind=='MP'
    f,a=t.args
    return app(app(S(x.type,a.type,t.type),abstract(x,f)),abstract(x,a))

# Certificate uses only K/S leaves; each MP must match exact formula types.
def certificate(t):
    lines=[];seen={}
    def visit(n):
        if n in seen:return seen[n]
        if n.kind=='MP':
            f,a=map(visit,n.args);step=('MP',f,a)
        else:
            assert n.kind in('K','S');step=(n.kind,*n.args)
        seen[n]=len(lines);lines.append(step);return seen[n]
    last=visit(t);assert last==len(lines)-1
    return lines

def replay(lines):
    values=[]
    for s in lines:
        if s[0]=='K':v=K(*s[1:]).type
        elif s[0]=='S':v=S(*s[1:]).type
        else:
            assert s[0]=='MP'
            f,a=values[s[1]],values[s[2]]
            assert f[0]=='I'and f[1]==a
            v=f[2]
        values.append(v)
    return values[-1]

def main():
    a=var('a',A);k=var('k',I(A,F))
    lift=abstract(a,abstract(k,app(k,a)))
    assert lift.type==I(A,J(A))
    ja=var('ja',J(A));jab=var('jab',J(I(A,B)));nb=var('nb',I(B,F))
    ab=var('ab',I(A,B))
    inner=abstract(ab,app(nb,app(ab,a)))
    mid=abstract(a,app(jab,inner))
    out=app(ja,mid)
    mp=abstract(ja,abstract(jab,abstract(nb,out)))
    assert mp.type==I(J(A),I(J(I(A,B)),J(B)))
    identity=ident(F)
    templates=[]
    for name,t in [('lift',lift),('mp_transfer',mp),('identity',identity)]:
        cert=certificate(t);assert replay(cert)==t.type
        templates.append({'name':name,'statement':t.type,'steps':cert,'line_count':len(cert)})
    # Peirce(F,A) is exactly j(EFQ_A); no extra native row is needed.
    peirce=I(I(I(F,A),F),F)
    assert J(I(F,A))==peirce
    result={'status':'K_S_MP_CERTIFICATES_PASS','templates':templates,
      'j_ex_falso_is_peirce_F_A':True,
      'scope':'Exact fixed schematic K/S/MP proofs; compile K/S/Peirce leaves through the existing dominated-rho8 adapter.'}
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'status':result['status'],'line_counts':{r['name']:r['line_count']for r in templates},'j_ex_falso_is_peirce':True}))
if __name__=='__main__':main()
