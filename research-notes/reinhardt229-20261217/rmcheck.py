"""Check the entire controller of the three-command ZFR construction.

This module compares all instruction destinations of the literal register
transcript to a small list of programs.  Local pc numbers are zero-based.
Registers are (n,t,w,a,d,h,s1,s2,p). See the accompanying paper for
the unbounded loop invariants. No optimization modules are imported.
"""
import calculus_rdc_v8 as c
if not __debug__:
    raise RuntimeError("Assertions are required")

def inc(r,j): return ("INC",r,j,-1)
def dec(r,j,k): return ("DEC",r,j,k)
def jump(j): return ("JMP",-1,j,-1)

def move(x,y): return [dec(x,1,2),inc(y,0)]
def unpair(x,y):
    return [dec(x,1,6),dec(6,2,3),inc(7,0),dec(7,4,5),inc(6,3),
            inc(6,0),dec(7,7,8),inc(x,6),dec(6,9,10),inc(y,8)]
def save(r):
    # Push the top, replace by 0 or register r.
    code=[dec(2,1,2),inc(6,0),inc(1,3),dec(6,4,5),inc(7,2),
          dec(1,6,7),inc(6,5),dec(6,3,8),dec(7,9,10),inc(2,8)]
    if r:
        code += [dec(r,11,13),inc(1,12),inc(6,10),dec(6,14,15),inc(r,13)]
    return code
op=[dec(2,1,6),dec(6,2,3),inc(7,0),dec(7,4,5),inc(6,3),inc(6,0),
    dec(7,7,8),inc(2,6),inc(1,9),dec(6,10,11),inc(7,8),dec(1,12,13),
    inc(6,11),dec(6,9,14)]+[inc(1,j) for j in range(15,21)]+[dec(7,14,21)]
def compare(same,different):
    # Destructively compare h and s1. Both are 0 on exit.
    return [dec(5,1,4),dec(6,2,3),jump(0),jump(5),dec(6,5,same),
            dec(5,6,7),dec(5,6,7),dec(6,8,9),jump(5),jump(different)]
def check(prog):
    n=len(prog)
    seen=set()
    def add(pos,ls):
        for j,(k,r,x,y) in enumerate(ls):
            expected=(k,r,x+pos if x!=-1 else -1,y+pos if y!=-1 else -1)
            assert 0<=pos+j<n and pos+j not in seen
            assert prog[pos+j]==expected,(pos+j,prog[pos+j],expected)
            seen.add(pos+j)
        return pos+len(ls)
    add(0,compare(10,11))
    add(10,[("HALT",-1,-1,-1)])
    add(11,unpair(2,5))
    add(21,[dec(8,1,2),jump(7),dec(0,3,5),inc(7,4),inc(6,2),
            inc(0,6),dec(6,5,7)])
    add(28,unpair(8,3))
    add(38,[dec(3,1,n-8-38),dec(3,2,n-82-38)])

    # Decode the unguarded logical heads using only common macros.
    # H,D before their individual unpairings are the old cache b and u.
    steps=("H D O + Y A D O X D O D A O H A O O O "
           "D H O + + + H O + Z + + O "
           "H A O + D O + H D O + A O + O "
           "A H O + Z + + O D O H O + D H O + Z + + O A O O")
    pc=40
    a,d,h,u,b,t0=map(c.sVar,('a','d','h','u','b','t0'))
    reg={'A':a,'D':u,'H':b}
    top,stk=t0,[]
    for x in steps.split():
        if x in ('X','Y'):
            k,old,fresh=('H',b,h) if x=='Y' else ('D',u,d)
            assert reg[k]==old
            pc=add(pc,unpair(8,5 if k=='H' else 4))
            reg[k]=fresh
        elif x in ('A','D','H','Z'):
            pc=add(pc,save({'Z':0,'A':3,'D':4,'H':5}[x]))
            stk.insert(0,top)
            top=reg.get(x,c.sInt(0))
        else:
            assert x in ('+','O')
            pc=add(pc,[inc(1,1)] if x=='+' else op)
            if x=='+':
                if top.kind=='INT':top=c.sInt(top.val+1)
                elif top.kind=='I':top=c.sQ(top.b,top.a)
                elif top.kind=='Q':top=c.sM(top.b,top.a)
                elif top.kind=='M':top=c.sE(top.a,top.b)
                else:raise AssertionError(top)
            else:
                top=c.sI(stk.pop(0),top)
    assert pc==966 and reg=={'A':a,'D':d,'H':h}
    assert [top]+stk==[c.sAxA16(a,d,h),c.sAxA5p(a,d,h),c.sAxA2(d,h),
                       c.sAxA7(a,d,h,u),c.sQ(u,b),t0]
    # Comparison of a to h. On equality clear t. Then compare a to d.
    add(n-110,[dec(3,1,3),inc(7,2),inc(6,0)])
    add(n-107,compare(10,11))
    add(n-97,[dec(1,0,1)])
    add(n-96,move(7,6))
    add(n-94,move(4,5))
    add(n-92,compare(10,83))
    # MP builds I(t,d+x) via the common macros, and compares it to h.
    add(n-82,unpair(8,4))
    add(n-72,save(4))
    add(n-57,op)
    add(n-36,move(1,6))
    add(n-34,compare(10,25))
    add(n-24,save(4))
    add(n-9,[jump(21-(n-9))])
    # SHIFT replaces t by h, then compares t_old + h_old against one.
    add(n-8,[dec(1,1,2),inc(6,0),dec(5,3,5),inc(1,4),inc(6,2),
             dec(6,6,7),inc(5,5),inc(6,-(n-8))])
    assert seen==set(range(966))|set(range(n-110,n))
    print("Controller: all",len(seen),"physical exterior records, including the",
          "five saved heads and the exact comparison fall-through")
