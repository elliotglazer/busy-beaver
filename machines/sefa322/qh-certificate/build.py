from pathlib import Path
import sys,json,gzip,hashlib
sys.dont_write_bytecode=True
lane=Path(sys.argv[1]);sys.path.insert(0,str(lane))
from sum_bound_quotient import BoundSums
import sum_quotient
dest=Path(__file__).resolve().parent
class Extension(BoundSums):
    def axiom(self,i,a,b,c):
        if i==20:return self.E(self.C(self.H,self.Z),self.C(self.S,self.Z))
        if i==21:return self.E(self.C(self.H,self.S),self.C(self.EXP,self.H))
        return super().axiom(i,a,b,c)
p=Extension();p.H=p.a.put('H');p.a.limit=3000000;p.proof_limit=3000000
a,b,x=p.coords;ha,hb=p.cp(p.H,a),p.cp(p.H,b)
ea,eb=p.cp(p.EXP,ha),p.cp(p.EXP,hb)
raws=[p.mismatch(a,b),p.mismatch(ha,hb),p.mismatch(ea,eb)]
A,B,C=map(p.nn,raws)
F=p.minus(A,B);G=p.minus(A,C);gap=p.minus(F,G)
faces=[]
for i in (0,1):
    face=p.finite_zero(p.cp(F,p.zeros[i]),[1-i])
    faces.append(p.align(face,p.C(F,p.zeros[i]),p.Z))
print('zero faces',faces,flush=True)
QEXP=p.import_facts(lane/'sum-quotient-exponent.json.gz',['exponent_guard'])['exponent_guard']
guard=p.align(p.inst(QEXP,p.pack3([ha,hb,p.Z])),p.minus(B,C),p.Z)
def mask(A,B,C):
    F=p.minus(A,B);G=p.minus(A,C);gap=p.minus(F,G);s=p.nn(p.minus(B,C))
    return p.aa(p.plus(G,gap),s),p.aa(F,s)
template=p.truth_identity(*mask(*(p.boolean(i) for i in range(3))),3)
arg=p.Z
for raw in reversed(raws):arg=p.P(raw,arg)
mid=p.align(p.inst(template,arg),*mask(A,B,C))
one=p.liftN(guard);one=p.trans(one,p.prove(p.eq(one)[1],p.one))
lhs=p.plus(G,gap)
def discharge(t):
    v=p.liftAnd(p.refl(t),one)
    return p.trans(v,p.prove(p.eq(v)[1],t))
rec=p.trans(p.sym(discharge(lhs)),p.trans(mid,discharge(F)))
both=p.pack3([p.cp(p.S,a),p.cp(p.S,b),x])
l=p.inst(p.ax(21),a);r=p.inst(p.ax(21),b)
eqh=p.liftN(p.mismatch_cong(l,r))
eqs=p.prove(p.C(A,both),A)
step=p.align(p.liftSub(eqs,eqh),p.C(F,both),G)
rec=p.align(p.trans(p.plus_eq(p.canonical_eq(step),p.refl(gap)),rec),p.plus(p.cp(F,both),gap),F)
print('successor',rec,flush=True)
out=p.weak_zero_pair(F,gap,*faces,rec)
out=p.align(out,F,p.Z)
# Spell out four independently readable endpoints, leaving all Cartesian
# normalization as actual proof rows.
a,b,x=p.L,p.C(p.L,p.R),p.C(p.R,p.R)
neg=lambda a:p.C(p.N,a)
minus=lambda a,b:p.C(p.SUB,p.P(a,b))
plus=lambda a,b:p.C(p.ADD,p.P(a,b))
delta=lambda a,b:neg(plus(minus(a,b),minus(b,a)))
hyp=delta(a,b);old=delta(p.C(p.H,a),p.C(p.H,b))
new=delta(p.C(p.EXP,p.C(p.H,a)),p.C(p.EXP,p.C(p.H,b)))
failure=minus(hyp,old);g=minus(hyp,new);d=minus(failure,g)
pack=lambda a,b,c:p.P(a,p.P(b,c))
u=pack(p.C(p.S,a),p.C(p.S,b),x)
faces=[p.align(faces[0],p.C(failure,pack(p.Z,b,x)),p.Z),p.align(faces[1],p.C(failure,pack(a,p.Z,x)),p.Z)]
rec=p.align(rec,plus(p.C(failure,u),d),failure)
out=p.align(out,failure,p.Z)
# The supplier's dependency slicer preserves each actual AX/MP row.
sum_quotient.HERE=dest
sum_quotient.save(p,{'zero_face_0':faces[0],'zero_face_1':faces[1],'successor_gap':rec,'QH':out},'qh-symbolic',max_bytes=90000000)
path=dest/'qh-symbolic.json.gz';cert=json.loads(gzip.decompress(path.read_bytes()));cert['schemas']=22;cert['extra_axioms']=['H zero','H successor'];path.write_bytes(gzip.compress((json.dumps(cert,separators=(',',':'))+'\n').encode(),mtime=0))
print(hashlib.sha256(path.read_bytes()).hexdigest())

