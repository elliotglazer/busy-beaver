"""The order axioms needed by the unary-exp presentation of EA."""
from sum_quantifier_witness import Extraction
from sum_quantifiers import save


class EAOrder(Extraction):
    def diagonal_implication(self,antecedent,consequent):
        a,b,c=self.coords
        f=self.minus(antecedent,consequent)
        faces=[]
        for i in range(2):
            face=self.finite_zero(self.cp(f,self.zeros[i]),[1-i])
            faces.append(self.deep_align(face,self.C(f,self.zeros[i]),self.Z))
        both=self.pack3([self.cp(self.S,a),self.cp(self.S,b),c])
        joint=self.prove(self.C(f,both),f)
        return self.zero_pair_parameter(f,faces[0],faces[1],joint)

    def facts(self):
        a,b,c=self.coords
        le=lambda x,y:self.nn(self.minus(x,y))
        successor=self.cp(self.S,b)
        old=le(a,successor)
        expanded=self.either(le(a,b),self.eqfn(a,successor))
        strict=self.nn(self.nn(self.minus(successor,a)))
        return {
            'successor_not_zero':self.prove(self.eqfn(self.cp(self.S,self.I),self.Z),self.Z),
            'le_zero':self.prove(le(self.I,self.Z),self.eqfn(self.I,self.Z)),
            'le_successor_forward':self.diagonal_implication(old,expanded),
            'le_successor_reverse':self.diagonal_implication(expanded,old),
            'strict_successor_le_forward':self.diagonal_implication(strict,le(a,b)),
            'strict_successor_le_reverse':self.diagonal_implication(le(a,b),strict)}


def main():
    p=EAOrder();facts=p.facts()
    n=lambda a:p.C(p.N,a)
    sub=lambda a,b:p.C(p.SUB,p.P(a,b))
    add=lambda a,b:p.C(p.ADD,p.P(a,b))
    band=lambda a,b:sub(a,n(b))
    either=lambda a,b:n(band(n(a),n(b)))
    eq=lambda a,b:n(add(sub(a,b),sub(b,a)))
    a,b,_=p.coords;sb=p.C(p.S,b)
    old=n(sub(a,sb));expanded=either(n(sub(a,b)),eq(a,sb))
    strict=n(n(sub(sb,a)));weak=n(sub(a,b))
    endpoints={
        'successor_not_zero':(eq(p.C(p.S,p.I),p.Z),p.Z),
        'le_zero':(n(sub(p.I,p.Z)),eq(p.I,p.Z)),
        'le_successor_forward':(sub(old,expanded),p.Z),
        'le_successor_reverse':(sub(expanded,old),p.Z),
        'strict_successor_le_forward':(sub(strict,weak),p.Z),
        'strict_successor_le_reverse':(sub(weak,strict),p.Z)}
    facts={key:p.deep_align(proof,*endpoints[key]) for key,proof in facts.items()}
    save(p,facts,'sum-ea-order')


if __name__=='__main__':main()
