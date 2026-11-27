"""Arity-free unary-combinator presentation of equational PRA.
All natural numbers decode to valid closed primitive-recursive functions,
and all natural numbers decode to valid individual terms. No function is run.
This is a reference proof-search program, not yet a literal binary TM.
"""
import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path
from time import perf_counter
from pra_search import seq, unseq


def pair(a,b): return (a+b)*(a+b+1)//2+b

def unpair(n):
    w=(isqrt(8*n+1)-1)//2
    b=n-w*(w+1)//2
    return w-b,b

# Every natural function code is valid. Atomic payloads are ignored.
FZ,FS,FL,FR=0,1,2,3

def comp(f,g): return 7*pair(f,g)+4

def fan(f,g): return 7*pair(f,g)+5

def rec(f,g): return 7*pair(f,g)+6

# Every natural individual-term code is valid. Zero payloads are ignored.
def var(n): return 4*n
ZERO=1

def prod(a,b): return 4*pair(a,b)+2

def app(f,t): return 4*pair(f,t)+3

def succ(t): return app(FS,t)
ONE=succ(ZERO)


def term_children(t):
    tag=t%4
    if tag==2: return list(unpair(t//4))
    if tag==3: return [unpair(t//4)[1]]
    return []


def substitute(t,x,replacement):
    done={}
    stack=[(t,False)]
    while stack:
        code,exit=stack.pop()
        if code in done: continue
        tag=code%4
        if tag==0:
            done[code]=replacement if code//4==x else code
        elif tag==1:
            done[code]=code
        elif not exit:
            stack.append((code,True))
            stack.extend((a,False) for a in term_children(code))
        elif tag==2:
            a,b=unpair(code//4)
            done[code]=prod(done[a],done[b])
        else:
            f,a=unpair(code//4)
            done[code]=app(f,done[a])
    return done[t]


def variables(t):
    out,seen,stack=set(),set(),[t]
    while stack:
        code=stack.pop()
        if code in seen: continue
        seen.add(code)
        if code%4==0: out.add(code//4)
        stack.extend(term_children(code))
    return out


def unfold(t):
    tag=t%4
    if tag==2:
        a,b=unpair(t//4)
        if a%4==3 and b%4==3:
            f,x=unpair(a//4); g,y=unpair(b//4)
            if f%7==2 and g%7==3 and x==y:
                return x
        return None
    if tag!=3: return None
    f,x=unpair(t//4)
    kind=f%7
    if kind==0: return ZERO
    if kind in (2,3) and x%4==2:
        a,b=unpair(x//4)
        return a if kind==2 else b
    if kind==4:
        g,h=unpair(f//7)
        return app(g,app(h,x))
    if kind==5:
        g,h=unpair(f//7)
        return prod(app(g,x),app(h,x))
    if kind==6 and x%4==2:
        n,parameter=unpair(x//4)
        g,h=unpair(f//7)
        if n%4==1: return app(g,parameter)
        if n%4==3:
            fs,pred=unpair(n//4)
            if fs%7==1:
                return app(h,prod(pred,prod(app(f,prod(pred,parameter)),parameter)))
    return None


def check_steps(steps,history=False):
    proved=[]
    for ins in steps:
        if not ins or any(not isinstance(x,int) or x<0 for x in ins): return None
        tag,*data=ins
        def reference(i): return i<len(proved)
        if tag==0 and len(data)==1:
            eq=(data[0],data[0])
        elif tag==1 and len(data)==1:
            right=unfold(data[0])
            if right is None: return None
            eq=(data[0],right)
        elif tag==2 and len(data)==1 and reference(data[0]):
            eq=tuple(reversed(proved[data[0]]))
        elif tag==3 and len(data)==2 and all(reference(i) for i in data):
            ab,bc=(proved[i] for i in data)
            if ab[1]!=bc[0]: return None
            eq=(ab[0],bc[1])
        elif tag==4 and len(data)==3 and reference(data[0]):
            i,x,t=data
            eq=tuple(substitute(a,x,t) for a in proved[i])
        elif tag==5 and len(data)==3 and reference(data[0]):
            i,x,context=data
            eq=tuple(substitute(context,x,a) for a in proved[i])
        elif tag==6 and len(data)==8 and all(reference(i) for i in data[:3]):
            i,j,k,x,z,g,h,w=data
            if x==z or z in variables(g) or z in variables(h): return None
            base=(substitute(g,x,ZERO),substitute(h,x,ZERO))
            step1=(substitute(g,x,succ(var(x))),substitute(w,z,g))
            step2=(substitute(w,z,h),substitute(h,x,succ(var(x))))
            if (proved[i],proved[j],proved[k])!=(base,step1,step2): return None
            eq=(g,h)
        else:
            return None
        proved.append(eq)
    if history: return proved
    return proved[-1] if proved else None


def check_code(n):
    coded=unseq(n)
    if coded is None: return None
    return check_steps([unseq(step) for step in coded])


def refutation(n): return check_code(n)==(ZERO,ONE)


def search(limit=None):
    n=0
    while limit is None or n<limit:
        if refutation(n): return n
        n+=1
    return None


class ExampleBuilder:
    """Small test author; it is not part of the proof checker/search."""
    def __init__(self): self.steps=[]; self.eqs=[]
    def add(self,row):
        self.steps.append(row)
        result=check_steps(self.steps,True)
        assert result is not None
        self.eqs=result
        return len(result)-1
    def chain(self,i,j): return self.add([3,i,j])
    def norm(self,t,fuel=80):
        assert fuel>0
        direct=unfold(t)
        if direct is not None:
            i=self.add([1,t]); j=self.norm(direct,fuel-1)
            return self.chain(i,j)
        children=term_children(t)
        current=t
        proof=self.add([0,t])
        for place,child in enumerate(children):
            ci=self.norm(child,fuel-1)
            newchild=self.eqs[ci][1]
            if child==newchild: continue
            hole=max(variables(current)|variables(child)|variables(newchild)|{0})+1
            tag=current%4
            if tag==2:
                a,b=unpair(current//4)
                context=prod(var(hole),b) if place==0 else prod(a,var(hole))
            else:
                f,a=unpair(current//4); context=app(f,var(hole))
            lifted=self.add([5,ci,hole,context])
            proof=self.chain(proof,lifted)
            current=self.eqs[proof][1]
        if current!=t and unfold(current) is not None:
            return self.chain(proof,self.norm(current,fuel-1))
        return proof


def self_test():
    started=perf_counter()
    for n in range(1000):
        a,b=unpair(n); assert pair(a,b)==n
        assert all(child<n for child in term_children(n))
        if n%7>=4: assert all(child<n for child in unpair(n//7))
    identity=fan(FL,FR)
    add=rec(identity,comp(FS,comp(FL,FR)))
    x,z=var(0),var(1)
    g,h,w=app(add,prod(x,ZERO)),x,succ(z)
    b=ExampleBuilder()
    i=b.norm(substitute(g,0,ZERO))
    assert b.eqs[i][1]==ZERO
    j=b.norm(substitute(g,0,succ(x)))
    assert b.eqs[j][1]==succ(g)
    k=b.add([0,succ(x)])
    end=b.add([6,i,j,k,0,1,g,h,w])
    assert b.eqs[end]==(g,h)
    wrong=[row[:] for row in b.steps]
    wrong[-1][3]=i
    assert check_steps(wrong) is None
    wrong=[row[:] for row in b.steps]
    wrong[-1][5]=0
    assert check_steps(wrong) is None
    code=seq([seq(row) for row in b.steps])
    assert check_code(code)==(g,h)
    assert not refutation(code)
    assert check_steps([[1,prod(app(FL,x),app(FR,x))]])==(prod(app(FL,x),app(FR,x)),x)
    assert search(20000) is None
    data=Path(__file__).read_bytes()
    return {'status':'PASS','presentation':'Unary paired-input equational PRA',
            'proof_rules':7,'function_constructors':7,'term_constructors':4,
            'well_formedness_or_arity_checker':False,
            'example':'R(identity,successor-of-previous)(pair(x,0))=x by uniqueness induction',
            'proof_steps':len(b.steps),'encoded_proof_bits':code.bit_length(),
            'max_example_term_bits':max(max(eq) for eq in b.eqs).bit_length(),
            'negative_controls':2,'bounded_search_codes':20000,
            'seconds':perf_counter()-started,'sha256':hashlib.sha256(data).hexdigest(),
            'literal_binary_tm':False,'state_count':None}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--self-test',action='store_true')
    parser.add_argument('--search',action='store_true')
    parser.add_argument('--search-limit',type=int)
    args=parser.parse_args()
    if args.self_test:
        result=self_test()
        Path(__file__).with_suffix('.test.json').write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result))
    elif args.search or args.search_limit is not None:
        found=search(args.search_limit)
        if found is not None: print('PRA refutation found; code bits:',found.bit_length())
    else: parser.print_help()
