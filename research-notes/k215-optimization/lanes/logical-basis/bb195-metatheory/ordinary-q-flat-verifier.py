"""Capped implementation of an ordinary Q Hilbert proof-prefix verifier.
This is separate from the Q-to-native compiler. Resource exhaustion is not
logical rejection. There is no axiom or rule admitting arbitrary conclusions.
"""
from dataclasses import dataclass

class Invalid(ValueError): pass
class ResourceLimit(RuntimeError): pass

@dataclass(frozen=True)
class Limits:
    fields: int = 4096
    field_bits: int = 256
    depth: int = 64
    work: int = 200000

class Budget:
    def __init__(self, limits=Limits()): self.limits=limits; self.work=0
    def tick(self, depth=0):
        self.work+=1
        if self.work>self.limits.work or depth>self.limits.depth:
            raise ResourceLimit('work/depth cap')

F=('f',)
def V(i): return ('v',i)
Z=('z',)
def Su(t): return ('s',t)
def Add(t,u): return ('+',t,u)
def Mul(t,u): return ('*',t,u)
def Eq(t,u): return ('e',t,u)
def I(a,b): return ('i',a,b)
def Q(x,a): return ('q',x,a)
def Not(a): return I(a,F)
def Ex(x,a): return Not(Q(x,Not(a)))
def close(labels,a):
    for x in reversed(labels): a=Q(x,a)
    return a

x,y,z,u=map(V,range(4))
EQ_AXIOMS=(
    close([0],Eq(x,x)),
    close([0,1],I(Eq(x,y),Eq(y,x))),
    close([0,1,2],I(Eq(x,y),I(Eq(y,z),Eq(x,z)))),
    close([0,1],I(Eq(x,y),Eq(Su(x),Su(y)))),
    close([0,1,2,3],I(Eq(x,z),I(Eq(y,u),Eq(Add(x,y),Add(z,u))))),
    close([0,1,2,3],I(Eq(x,z),I(Eq(y,u),Eq(Mul(x,y),Mul(z,u))))),
)
Q_AXIOMS=(
    close([0],Not(Eq(Su(x),Z))),
    close([0,1],I(Eq(Su(x),Su(y)),Eq(x,y))),
    close([0],Eq(Add(x,Z),x)),
    close([0,1],Eq(Add(x,Su(y)),Su(Add(x,y)))),
    close([0],Eq(Mul(x,Z),Z)),
    close([0,1],Eq(Mul(x,Su(y)),Add(Mul(x,y),x))),
    close([0],I(Not(Eq(x,Z)),Ex(1,Eq(Su(y),x)))),
)
RULE_NAMES=('K','S','Peirce','EF','UI','QK','V','EQ','Q','MP','GEN')

class Reader:
    def __init__(self, xs, budget): self.xs=xs; self.pos=0; self.budget=budget
    def get(self):
        self.budget.tick()
        if self.pos>=len(self.xs): raise Invalid('truncated field stream')
        v=self.xs[self.pos]; self.pos+=1; return v
    def block(self,n):
        if n>len(self.xs)-self.pos: raise Invalid('block length exceeds remaining fields')
        z=self.xs[self.pos:self.pos+n]; self.pos+=n; return z
    def end(self):
        if self.pos!=len(self.xs): raise Invalid('trailing fields')
    def term(self,depth=0):
        self.budget.tick(depth); t=self.get()
        if t==0: return V(self.get())
        if t==1: return Z
        if t==2: return Su(self.term(depth+1))
        if t in (3,4):
            a=self.term(depth+1); b=self.term(depth+1)
            return Add(a,b) if t==3 else Mul(a,b)
        raise Invalid('term tag')
    def formula(self,depth=0):
        self.budget.tick(depth); t=self.get()
        if t==0: return F
        if t==1: return Eq(self.term(depth+1),self.term(depth+1))
        if t==2: return I(self.formula(depth+1),self.formula(depth+1))
        if t==3:
            label=self.get(); return Q(label,self.formula(depth+1))
        raise Invalid('formula tag')

def term_fv(t,b,depth=0):
    b.tick(depth)
    if t[0]=='v': return {t[1]}
    if t[0]=='z': return set()
    if t[0]=='s': return term_fv(t[1],b,depth+1)
    return term_fv(t[1],b,depth+1)|term_fv(t[2],b,depth+1)

def free_in(a,x,b,depth=0):
    b.tick(depth)
    if a[0]=='f': return False
    if a[0]=='e': return x in term_fv(a[1],b,depth+1)|term_fv(a[2],b,depth+1)
    if a[0]=='i': return free_in(a[1],x,b,depth+1) or free_in(a[2],x,b,depth+1)
    return a[1]!=x and free_in(a[2],x,b,depth+1)

def subst_term_matches(a,x,t,out,b,depth=0):
    b.tick(depth)
    if a[0]=='v': return out==(t if a[1]==x else a)
    if a[0]=='z': return out==a
    if out[0]!=a[0]: return False
    if a[0]=='s': return subst_term_matches(a[1],x,t,out[1],b,depth+1)
    return (subst_term_matches(a[1],x,t,out[1],b,depth+1) and
            subst_term_matches(a[2],x,t,out[2],b,depth+1))

def subst_matches(a,x,t,out,t_fv,b,depth=0):
    b.tick(depth)
    if a[0]=='f': return out==F
    if out[0]!=a[0]: return False
    if a[0]=='e':
        return (subst_term_matches(a[1],x,t,out[1],b,depth+1) and
                subst_term_matches(a[2],x,t,out[2],b,depth+1))
    if a[0]=='i':
        return (subst_matches(a[1],x,t,out[1],t_fv,b,depth+1) and
                subst_matches(a[2],x,t,out[2],t_fv,b,depth+1))
    if out[1]!=a[1]: return False
    y=a[1]
    if y==x: return out==a
    if y in t_fv and free_in(a[2],x,b): return False
    return subst_matches(a[2],x,t,out[2],t_fv,b,depth+1)

def match(pattern,a,env,b,depth=0):
    b.tick(depth)
    if isinstance(pattern,str):
        if pattern in env: return env[pattern]==a
        env[pattern]=a; return True
    return (a[0]==pattern[0] and len(a)==len(pattern) and
            all(match(p,q,env,b,depth+1) for p,q in zip(pattern[1:],a[1:])))

SCHEMAS=(I('A',I('B','A')),
         I(I('A',I('B','C')),I(I('A','B'),I('A','C'))),
         I(I(I('A','B'),'A'),'A'),I(F,'A'))

def valid_row(rule,a,ann,previous,b):
    if rule<0 or rule>=len(RULE_NAMES): return False
    if rule<=3: return not ann and match(SCHEMAS[rule],a,{},b)
    if rule==4:
        r=Reader(ann,b)
        tfields=r.block(r.get()); r.end()
        tr=Reader(tfields,b); t=tr.term(); tr.end()
        if a[0]!='i' or a[1][0]!='q': return False
        return subst_matches(a[1][2],a[1][1],t,a[2],term_fv(t,b),b)
    if rule==5:
        if ann or a[0]!='i' or a[1][0]!='q' or a[1][2][0]!='i': return False
        label=a[1][1]; c,d=a[1][2][1:]
        return a[2]==I(Q(label,c),Q(label,d))
    if rule==6:
        return (not ann and a[0]=='i' and a[2][0]=='q' and a[2][2]==a[1]
                and not free_in(a[1],a[2][1],b))
    if rule in (7,8):
        axs=EQ_AXIOMS if rule==7 else Q_AXIOMS
        return len(ann)==1 and ann[0]<len(axs) and a==axs[ann[0]]
    if rule==9:
        if len(ann)!=2 or any(k>=len(previous) for k in ann): return False
        major,minor=(previous[k] for k in ann)
        return major==I(minor,a)
    if len(ann)!=2 or ann[0]>=len(previous): return False
    return a==Q(ann[1],previous[ann[0]])

def verify_fields(xs,require_refutation=True,limits=Limits()):
    if len(xs)>limits.fields: raise ResourceLimit('field cap')
    if any(type(v) is not int or v<0 for v in xs): raise Invalid('non-natural field')
    if any(v.bit_length()>limits.field_bits for v in xs): raise ResourceLimit('field bit cap')
    b=Budget(limits); r=Reader(xs,b); n=r.get()
    if n<1 or n>len(xs)-r.pos: raise Invalid('row count')
    previous=[]; rules=[]
    for i in range(n):
        rr=Reader(r.block(r.get()),b)
        rule=rr.get(); fr=Reader(rr.block(rr.get()),b); a=fr.formula(); fr.end()
        ann=rr.block(rr.get()); rr.end()
        if not valid_row(rule,a,ann,previous,b): raise Invalid(f'invalid row {i}')
        previous.append(a); rules.append(rule)
    r.end()
    if require_refutation and previous[-1]!=F: raise Invalid('last formula is not False')
    return {'rows':n,'rules':rules,'last':previous[-1], 'work':b.work}

def term_tokens(t):
    if t[0]=='v': return [0,t[1]]
    if t[0]=='z': return [1]
    if t[0]=='s': return [2]+term_tokens(t[1])
    return [3 if t[0]=='+' else 4]+term_tokens(t[1])+term_tokens(t[2])
def formula_tokens(a):
    if a[0]=='f': return [0]
    if a[0]=='e': return [1]+term_tokens(a[1])+term_tokens(a[2])
    if a[0]=='i': return [2]+formula_tokens(a[1])+formula_tokens(a[2])
    return [3,a[1]]+formula_tokens(a[2])
def record(rule,a,ann=()):
    ts=formula_tokens(a); rr=[rule,len(ts)]+ts+[len(ann)]+list(ann)
    return [len(rr)]+rr
def fields(rows): return [len(rows)]+[v for row in rows for v in record(*row)]
