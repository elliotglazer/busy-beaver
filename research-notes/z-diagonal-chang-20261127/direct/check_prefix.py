"""Check the protected logical heads at the splice using symbolic register values."""
from ports import bind
from intake import ops
from frozen_formula import I,Q,M,E,N,ex

def value(t):
    if isinstance(t,(str,int)):return t
    k,left,right=t
    n={"I":0,"M":1,"Q":2,"E":3}[k]
    return ("pair",value(left),value(right),n)

def run():
    stack=["previous tail"]
    top="old T"
    d,h="old D","old H"
    for op in ops[:164]:
        if op=="readH":
            assert h=="old H"
            h="H"
        elif op=="readD":
            assert d=="old D"
            d="D"
        elif op=="push":
            stack.append(top)
            top=0
        elif op=="cons":
            top=("pair",stack.pop(),top,0)
        elif op=="incT":
            top=top+1 if isinstance(top,int) else (*top[:3],top[3]+1)
        else:
            assert top==0 and op in ("copyH","copyD","copyA")
            top={"copyH":h,"copyD":d,"copyA":"A"}[op]
    a,d,h="A","D","H"
    heads=[I(Q(d,a),I(Q(d,I(a,h)),Q(d,h))),ex(d,E(h,d)),
        I(E(h,d),I(M(a,h),M(a,d))),I(M(h,d),I(E(h,a),M(a,d))),
        I(Q(d,Q(a,h)),Q(a,Q(d,h))),I(ex(d,Q(d,h)),h),
        I(I(I(h,"old D"),d),I(I(d,h),I(a,h)))]
    expected=list(map(value,heads+[Q("old D","old H"),"old T"]))
    assert [top,*reversed(stack[1:])]==expected
    assert stack[0]=="previous tail" and ops[164]=="push"
    return dict(unchanged_heads=7,first_replacement_operation="push",arbitrary_stack_tail=True)

if __name__=="__main__":
    print(run())
