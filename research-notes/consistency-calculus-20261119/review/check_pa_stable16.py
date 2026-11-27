"""Independent symbolic certificates for the stable cartesian PA reduction.

Only the frozen sixteen schemas, equality hypotheses, and exact modus ponens
are admitted. The worker generator and its proof routines are not imported.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'pa/astra62/cartesian-iterator16.json'
SITE = ROOT / 'pa/astra62/cartesian-iterator16.sites.json'

def tree(x):
    return tuple(map(tree, x)) if isinstance(x, list) else x

def I(a,b): return ('I',a,b)
def C(a,b): return ('C',a,b)
def J(a,b): return ('J',a,b)
def G(a,b): return ('Aux',J(a,b),'F')
def D(a): return ('Aux',a,'T')
P,Q,F='fst','snd','F'
E=J(P,Q)
def L(a): return J(P,C(a,Q))
def AT(a,b): return C(a,J(b,E))
def AND(a,b): return I(I(a,I(b,F)),F)
def ALL(a): return AND(AT(a,F),AT(a,C('succ',D(a))))

rows={k:tree(v) for k,v in json.loads(SOURCE.read_text())['schemas'].items()}
assert len(rows)==16
assert 'id_left' not in rows and 'id_right' not in rows
assert 'pair_left' not in rows and 'pair_right' not in rows
assert 'd_congruence' not in rows and 'd_naturality' not in rows

def instantiate(t,env):
    if isinstance(t,str): return env.get(t,t)
    return (t[0],*(instantiate(c,env) for c in t[1:]))

class Proof:
    def __init__(self,assumptions=()):
        self.assumptions=tuple(assumptions)
        self.lines=[]
    def append(self,formula,rule,args):
        self.lines.append((formula,rule,args))
        return len(self.lines)-1
    def ax(self,name,**env):
        assert set(env)<=set('abc')
        return self.append(instantiate(rows[name],env),'axiom',(name,env))
    def hyp(self,i):
        return self.append(self.assumptions[i],'hypothesis',(i,))
    def mp(self,p,q):
        f,g=self.lines[p][0],self.lines[q][0]
        assert isinstance(f,tuple) and f[0]=='I' and f[1]==g
        return self.append(f[2],'mp',(p,q))
    def ends(self,p):
        f=self.lines[p][0]
        assert isinstance(f,tuple) and f[0]=='Aux' and f[2]=='F'
        assert f[1][0]=='J'
        return f[1][1:]
    def refl(self,a):
        p=self.ax('first',a=a,b=F)
        h=C(P,J(a,F))
        return self.mp(self.mp(self.ax('global_euclidean',a=h,b=a,c=a),p),p)
    def sym(self,p):
        a,b=self.ends(p)
        return self.mp(self.mp(self.ax('global_euclidean',a=a,b=a,c=b),self.refl(a)),p)
    def trans(self,p,q):
        a,b=self.ends(p); b1,c=self.ends(q)
        assert b==b1
        r=self.mp(self.mp(self.ax('global_euclidean',a=b,b=a,c=c),self.sym(p)),q)
        return self.sym(r)
    def chain(self,*ps):
        out=ps[0]
        for p in ps[1:]: out=self.trans(out,p)
        return out
    def post(self,p,c):
        a,b=self.ends(p)
        return self.mp(self.ax('composition_left',a=a,b=b,c=c),p)
    def pre(self,c,p):
        a,b=self.ends(p)
        return self.mp(self.ax('composition_right',a=a,b=b,c=c),p)
    def ext(self,a,b,p,q):
        assert self.ends(p)==(C(P,a),C(P,b))
        assert self.ends(q)==(C(Q,a),C(Q,b))
        return self.mp(self.mp(self.ax('pair_extensionality',a=a,b=b),p),q)
    def pair(self,p,q):
        a,b=self.ends(p);c,d=self.ends(q)
        x,y=J(a,c),J(b,d)
        px=self.chain(self.ax('first',a=a,b=c),p,self.sym(self.ax('first',a=b,b=d)))
        qx=self.chain(self.ax('second',a=a,b=c),q,self.sym(self.ax('second',a=b,b=d)))
        return self.ext(x,y,px,qx)
    def distribute(self,a,b,c):
        x,y=C(J(a,b),c),J(C(a,c),C(b,c))
        proofs=[]
        for proj,name in ((P,'first'),(Q,'second')):
            proofs.append(self.chain(
                self.sym(self.ax('associate',a=proj,b=J(a,b),c=c)),
                self.post(self.ax(name,a=a,b=b),c),
                self.sym(self.ax(name,a=C(a,c),b=C(b,c)))))
        return self.ext(x,y,*proofs)
    def left_identity(self,h):
        proofs=[]
        for proj,name in ((P,'first'),(Q,'second')):
            proofs.append(self.chain(
                self.sym(self.ax('associate',a=proj,b=E,c=h)),
                self.post(self.ax(name,a=P,b=Q),h)))
        return self.ext(C(E,h),h,*proofs)
    def stable_composition(self,k,vproof):
        ve,v=self.ends(vproof)
        assert ve==C(v,E)
        return self.trans(self.ax('associate',a=k,b=v,c=E),self.pre(k,vproof))
    def stable_pair(self,ap,bp):
        ae,a=self.ends(ap);be,b=self.ends(bp)
        assert ae==C(a,E) and be==C(b,E)
        return self.trans(self.distribute(a,b,E),self.pair(ap,bp))
    def stable_imp(self,ap,bp):
        a=self.ends(ap)[1];b=self.ends(bp)[1]
        norm=self.ax('imp_as_arithmetic',a=a,b=b)
        return self.chain(self.post(norm,E),
                          self.stable_composition('impl',self.stable_pair(ap,bp)),self.sym(norm))
    def lift_identity(self):
        return self.pair(self.refl(P),self.left_identity(Q))
    def stable_d(self,ap):
        ae,a=self.ends(ap)
        assert ae==C(a,E)
        premise=self.trans(self.pre(a,self.lift_identity()),ap)
        return self.mp(self.ax('d_joint',a=a,b=a,c=E),premise)
    def d_congruence(self,ap,ab):
        a,b=self.ends(ab)
        assert self.ends(ap)==(C(a,E),a)
        premise=self.chain(self.pre(a,self.lift_identity()),ap,ab)
        joint=self.mp(self.ax('d_joint',a=a,b=b,c=E),premise)
        return self.trans(self.sym(self.stable_d(ap)),joint)
    def naturality(self,a,c):
        b=C(a,L(c))
        return self.mp(self.ax('d_joint',a=a,b=b,c=c),self.refl(b))
    def stable_congruence(self,ap,ab):
        a,b=self.ends(ab)
        assert self.ends(ap)==(C(a,E),a)
        return self.chain(self.sym(self.post(ab,E)),ap,ab)
    def imp_congruence(self,p,q):
        a,b=self.ends(p);c,d=self.ends(q)
        return self.chain(self.ax('imp_as_arithmetic',a=a,b=c),
                          self.pre('impl',self.pair(p,q)),
                          self.sym(self.ax('imp_as_arithmetic',a=b,b=d)))
    def imp_distribute(self,a,b,c):
        return self.chain(
            self.post(self.ax('imp_as_arithmetic',a=a,b=b),c),
            self.ax('associate',a='impl',b=J(a,b),c=c),
            self.pre('impl',self.distribute(a,b,c)),
            self.sym(self.ax('imp_as_arithmetic',a=C(a,c),b=C(b,c))))
    def boolean_composition(self,t,h):
        if t==F:
            return self.ax('zero_composition',a=h)
        if isinstance(t,tuple) and t[0]=='I':
            a,b=t[1:]
            return self.trans(self.imp_distribute(a,b,h),
                              self.imp_congruence(self.boolean_composition(a,h),self.boolean_composition(b,h)))
        return self.refl(C(t,h))
    def lift_at(self,hp,v):
        he,h=self.ends(hp)
        assert he==C(h,E)
        ve=J(v,E)
        p=self.ax('first',a=v,b=E)
        q=self.chain(self.ax('associate',a=h,b=Q,c=ve),
                     self.pre(h,self.ax('second',a=v,b=E)),hp)
        return self.trans(self.distribute(P,C(h,Q),ve),self.pair(p,q))
    def eval_transport(self,a,v,hp,vhp):
        he,h=self.ends(hp); vh,w=self.ends(vhp)
        assert he==C(h,E) and vh==C(v,h)
        left=self.chain(self.ax('associate',a=a,b=J(v,E),c=h),
                        self.pre(a,self.distribute(v,E,h)),
                        self.pre(a,self.pair(vhp,self.left_identity(h))))
        right=self.trans(self.ax('associate',a=a,b=L(h),c=J(w,E)),
                         self.pre(a,self.lift_at(hp,w)))
        return self.trans(left,self.sym(right))
    def universal_naturality(self,a,hp):
        h=self.ends(hp)[1]
        ah=C(a,L(h))
        base=self.eval_transport(a,F,hp,self.ax('zero_composition',a=h))
        successor=self.trans(self.ax('associate',a='succ',b=D(a),c=h),
                             self.pre('succ',self.naturality(a,h)))
        step=self.eval_transport(a,C('succ',D(a)),hp,successor)
        replace=self.imp_congruence(
            self.imp_congruence(base,self.imp_congruence(step,self.refl(F))),self.refl(F))
        result=self.trans(self.boolean_composition(ALL(a),h),replace)
        assert self.ends(result)==(C(ALL(a),h),ALL(ah))
        return result

def replay(cert):
    """Recheck raw recorded formulas without any derivation helper."""
    for i,(f,kind,args) in enumerate(cert.lines):
        if kind=='axiom':
            name,env=args
            assert f==instantiate(rows[name],env)
        elif kind=='hypothesis':
            assert f==cert.assumptions[args[0]]
        else:
            assert kind=='mp'
            p,q=args
            assert 0<=p<i and 0<=q<i
            assert cert.lines[p][0]==I(cert.lines[q][0],f)

def main():
    result=[]
    def record(name,proof,last,expected):
        replay(proof)
        assert proof.lines[last][0]==expected
        assert last==len(proof.lines)-1
        result.append({'lemma':name,'assumptions':proof.assumptions,
                       'conclusion':expected,'lines':len(proof.lines),
                       'proof_sha256':hashlib.sha256(json.dumps(proof.lines,separators=(',',':')).encode()).hexdigest()})
    a,b,c,d='x','y','z','w'
    p=Proof(); record('global reflexivity',p,p.refl(a),G(a,a))
    p=Proof(); record('left identity on arbitrary descriptors',p,p.left_identity(a),G(C(E,a),a))
    p=Proof(); record('pair distribution on arbitrary descriptors',p,p.distribute(a,b,c),G(C(J(a,b),c),J(C(a,c),C(b,c))))
    p=Proof([G(a,b),G(c,d)]); record('pair congruence',p,p.pair(p.hyp(0),p.hyp(1)),G(J(a,c),J(b,d)))
    p=Proof(); record('lift of the environment identity',p,p.lift_identity(),G(L(E),E))
    p=Proof([G(C(a,E),a)]); record('composition preserves a stable argument',p,p.stable_composition(b,p.hyp(0)),G(C(C(b,a),E),C(b,a)))
    p=Proof([G(C(a,E),a),G(C(b,E),b)]); record('pairing preserves stability',p,p.stable_pair(p.hyp(0),p.hyp(1)),G(C(J(a,b),E),J(a,b)))
    p=Proof([G(C(a,E),a),G(C(b,E),b)]); record('implication preserves stability',p,p.stable_imp(p.hyp(0),p.hyp(1)),G(C(I(a,b),E),I(a,b)))
    p=Proof([G(C(a,E),a)]); record('descent preserves stability',p,p.stable_d(p.hyp(0)),G(C(D(a),E),D(a)))
    p=Proof([G(C(a,E),a),G(a,b)]); record('descent congruence with a stable input',p,p.d_congruence(p.hyp(0),p.hyp(1)),G(D(a),D(b)))
    p=Proof([G(C(a,E),a),G(a,b)]); record('stability transfers across global equality',p,p.stable_congruence(p.hyp(0),p.hyp(1)),G(C(b,E),b))
    p=Proof(); record('descent naturality without stability assumptions',p,p.naturality(a,c),G(C(D(a),c),D(C(a,L(c)))))
    p=Proof(); record('every descriptor can be stabilized',p,p.stable_composition(a,p.left_identity(E)),G(C(C(a,E),E),C(a,E)))
    p=Proof(); fp=p.ax('zero_composition',a=E); record('the usable true predicate is stable',p,p.stable_imp(fp,fp),G(C(I(F,F),E),I(F,F)))
    p=Proof(); record('implication distributes over arbitrary environment substitution',p,p.imp_distribute(a,b,c),G(C(I(a,b),c),I(C(a,c),C(b,c))))
    p=Proof([G(C(c,E),c)]); record('lifted stable environment applied to an extension',p,p.lift_at(p.hyp(0),a),G(C(L(c),J(a,E)),J(a,c)))
    p=Proof([G(C(c,E),c)]); record('least-counterexample quantifier is natural at a stable environment',p,p.universal_naturality(a,p.hyp(0)),G(C(ALL(a),c),ALL(C(a,L(c)))))
    out={'scope':'Finite symbolic schema derivations, not a literal-machine qualification or a Lean build.',
         'schema_file_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
         'sites_file_sha256':hashlib.sha256(SITE.read_bytes()).hexdigest(),
         'lemmas':result,'total_lines':sum(x['lines'] for x in result)}
    (ROOT/'review/pa-stable16-check.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'lemmas':len(result),'checked_lines':out['total_lines'],'sites_sha256':out['sites_file_sha256']}))

if __name__=='__main__': main()
