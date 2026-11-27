"""Constructor-level PA196 backend adapter for the no-G K calculus.
No import from candidate generators, no large natural-number evaluation.
"""
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
I=lambda x,y:('I',x,y)
R=lambda x,y:('R',x,y)
Q=lambda x,y:('Q',x,y)
E=lambda x,y:('E',x,y)
W=lambda x,y:('wel',x,y)
A=lambda x,y:('wal',x,y)
Eq=lambda x,y:('weq',x,y)
N=lambda x:I(x,1)
Ex=lambda i,p:N(Q(i,N(p)))
X=lambda i,p:N(A(i,N(p)))

def trans(f):
    if not isinstance(f,tuple):return f
    op,a,b=f;aa,bb=trans(a),trans(b)
    return {'I':I,'R':lambda x,y:W(y,x),'Q':A,'E':Eq}[op](aa,bb)
def req(b,k,m):return Q(b,I(Q(b,I(R(b,k),m)),m))
def sub(a,b,k):return Q(k,I(R(k,a),R(k,b)))
def clos(a,b,k,m):return Q(b,I(R(b,k),N(Q(a,I(Q(a,I(sub(a,b,k),req(b,k,m))),m)))))
def core(a,b,c):return Q(c,I(clos(a,b,c,c),N(req(b,c,c))))
def preq(b,k,m):return A(b,I(A(b,I(W(k,b),m)),m))
def psub(a,b,k):return A(k,I(W(a,k),W(b,k)))
def pclos(a,b,k,m):return A(b,I(W(k,b),N(A(a,I(A(a,I(psub(a,b,k),preq(b,k,m))),m)))))
def pcore(a,b,c):return A(c,I(pclos(a,b,c,c),N(preq(b,c,c))))
def h1(d,h):return I(X(d,A(d,h)),h)
def h2(d,a,h):return I(A(d,A(a,h)),A(a,A(d,h)))
def h3(h,d,a):return I(W(h,d),I(Eq(h,a),W(a,d)))
def h4(h,d,a):return I(Eq(h,d),I(W(a,h),W(a,d)))
def h5(d,h):return X(d,Eq(h,d))
def h5new(d,h):return X(d,Eq(d,h))
def h6(d,a,h):return I(A(d,a),I(A(d,I(a,h)),A(d,h)))
def exchange(f):
    _,x,(_,y,z)=f
    return I(y,I(x,z))
a,b,c='a','b','c'
r1=Ex(a,E(a,b))
r2=I(Q(a,I(b,c)),I(Q(a,b),Q(a,c)))
r3=I(E(a,b),I(R(c,a),R(c,b)))
r4=I(Q(a,Q(b,c)),Q(b,Q(a,c)))
r5=I(E(c,a),I(R(c,b),R(a,b)))
r6=I(Ex(a,Q(a,c)),c)
assert trans(r1)==h5new(a,b) and trans(r1)!=h5(a,b)
assert trans(r2)==exchange(h6(a,b,c))
assert trans(r3)==exchange(h3(a,c,b))
assert trans(r4)==h2(a,b,c)
assert trans(r5)==h4(c,a,b)
assert trans(r6)==h1(a,c)
assert trans(core(a,b,c))==pcore(a,b,c)
# Equality vacuity stays literal. Membership vacuity uses swapped source endpoints.
delta=I(E(a,b),Q(c,E(a,b)))
vrel=I(R(a,b),Q(c,R(a,b)))
assert trans(delta)==I(Eq(a,b),A(c,Eq(a,b)))
assert trans(vrel)==I(W(b,a),A(c,W(b,a)))
report={'status':'pass','constructor_map':{'I(x,y)':'4*pair(x,y)','R(x,y)':'wel(y,x)=4*pair(y,x)+1','Q(i,p)':'wal(i,p)=4*pair(p,i)+2','E(x,y)':'weq(x,y)=4*pair(x,y)+3'},
        'retained_head_adapter':{'rho1':'changed head5(a,b), with equality arguments flipped','rho2':'exchange(head6(a,b,c))','rho3':'exchange(head3(a,c,b))','rho4':'head2(a,b,c)','rho5':'head4(c,a,b)','rho6':'head1(a,c)'},
        'safe_core_ast':pcore(a,b,c),'bundle':'N(I(eqVac(a,b,c),I(memVac(a,b,c),safeKCore(a,b,c))))',
        'guards':['c != a','c != b','u <= a for dominated rho8'],
        'vacuity_adapter':'K R-vacuity(a,b,c) is obtained from PA bundle(b,a,c); K equality-vacuity(a,b,c) from PA bundle(a,b,c).',
        'negative_control':'Original PA head5 fails literal equality with translated K rho1.',
        'scope':'Symbolic constructor and schema check; new numeric encoder/decoder induction, guards, source binding and machine proof remain separate obligations.'}
(HERE/'pa196-calibration-result.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','retained_head_adapter','negative_control']},indent=2))
