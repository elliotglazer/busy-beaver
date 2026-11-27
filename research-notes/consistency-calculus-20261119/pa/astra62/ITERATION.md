# Two iteration equations supply the arithmetic axioms

The 21-row version retains the cartesian and logical calculus in CARTESIAN.md, the equality-substitution row and the single descent row. Two pointwise equality schemas are its only special arithmetic recursion rows. The complete source has 7,208 register instructions and 303 distinct nodes, versus 8,459 and 328 in the 25-row axis version. This is a source saving. Its largest path is 72 and the original physical allocator is unsuitable.

Use J for the pointwise pair of unary numeric functions, C for composition, F for numeric zero, T for the designated true term of machine code zero, and E for ordinary pointwise equality. Define the unary descriptor It(f) on an input u. Decode u=Cn(n,s), then decode s=Cn(p,v). Starting at v, apply the function a↦f(Cn(a,p)) exactly n times. In ordinary PA, for each particular graph for f with a supplied proof of totality, PA proves existence of the finite coded iteration sequence by induction on n, extending a witness by one application of f. Induction also proves uniqueness of its last value. Insert the concrete graph into these fixed templates. This is a primitive-recursive proof construction indexed by a finite term; it requires no uniform arithmetic satisfaction predicate.

For arbitrary unary f,n,s write V(f,n,s)=C(It(f),J(n,s)). The two schemas are

    E(V(f,F,s), C(snd,s))
    E(V(f,S(n),s), C(f,J(V(f,n,s),C(fst,s))))

where S(n)=C(succ,n). All three operands remain independent. The outer parameter s packages arbitrary environment-dependent p and v.

## Equality before arithmetic

Fix any term a. In the base row take s=J(F,a), whose second projection is globally equal to a by a retained cartesian equation. Global transport and congruence under E replace the right-hand side of the base row by a. This gives E(L,a) for a concrete L. Apply the primitive equality-substitution schema with predicate z↦E(z,a) to E(L,a), using that same derivation for the premise E(L,a). This produces E(a,a). All adjustments to the extended environment use only cartesian global equalities, whose reflexivity follows independently from the left-identity equation and the Euclidean row. There is no assumption that arithmetic equality is already reflexive.

Ordinary symmetry and transitivity now follow by substitution and reflexivity, using predicates z↦E(z,b) and z↦E(a,z). For any fixed unary numerical function term k, E(a,b) implies E(C(k,a),C(k,b)): take a predicate comparing C(k,z) with C(k,b), and use symmetry or the reversed equality orientation as appropriate. More general pointwise contexts below follow by the same substitution into the explicit environment predicate. One need not derive a global equality merely from a theorem of pointwise equality.

## Addition and multiplication

Define two closed descriptors in the proof compiler, with no corresponding primitive constants or axiom rows:

    add = C(It(C(succ,fst)), J(snd,J(F,fst)))
    mul = C(It(add),         J(snd,J(fst,F)))

Read Add(x,y)=C(add,J(x,y)) and Mul(x,y)=C(mul,J(x,y)). By associativity, paired composition and the projections, the first expression evaluates V(C(succ,fst),y,J(F,x)); its initial value is x and its step is S of the previous value. The second expression evaluates V(add,y,J(x,F)); its initial value is zero, and its step applies add to the pair of the previous value and x. The two iteration schemas therefore supply E(Add(x,F),x), E(Add(x,S(y)),S(Add(x,y))), E(Mul(x,F),F), and E(Mul(x,S(y)),Add(Mul(x,y),x)). Every replacement outside the iterator is by global cartesian equality or pointwise numerical substitution. The descriptor inside It is fixed in each derivation. No equality-congruence or naturality schema for It is used.

## Successor misses zero

For a supplied environment, let Z(n)=V(F,n,J(F,T)). The base row and second projection give E(Z(F),T). The successor row and zero-composition give E(Z(S(n)),F). From E(S(n),F), equality substitution in the context Z gives E(Z(S(n)),Z(F)), hence E(T,F). Under E(T,F), substitution in the identity predicate gives T→F. T is a theorem; it is the old zero seed and also the identity instance I(0,0)=0. Thus E(S(n),F)→F. The proof uses designated truth of T, not a separate arithmetic inequality 1≠0.

In a substitution context carrying T as a parameter, use its lifted term C(T,snd); applying to J(n,id) returns T by projection and right identity. This avoids needing a separate primitive axiom that C(T,h)=T for arbitrary h.

## Successor is injective

Let K be the fixed unary step described on input Cn(v,p) by (snd(v),S(snd(v))). Explicitly, with k=C(snd,fst), let K=J(k,C(succ,k)). Put state(n)=V(K,n,J(F,J(F,F))), whose initial state is (F,F), and let prev(n) and cur(n) be its first and second projections. The two iteration equations and pointwise equality substitution into the projections give

    E(cur(F),F)
    E(cur(S(n)),S(cur(n)))
    E(prev(S(n)),cur(n)).

Apply the already derived full induction principle to the predicate E(cur(n),n). The base case is above and the step uses equality substitution into successor. The conclusion gives E(cur(n),n) for each n and then E(prev(S(n)),n). From E(S(x),S(y)), substitute into prev and use symmetry/transitivity to conclude E(x,y). This induction proof uses no arithmetic axiom other than the two iteration equations. In particular it never uses successor injectivity to prove its own induction step.

The conservative raw coding found by the bounded search uses J(x,y)=4Cn(x,y+3)+1, d(p)=4Cn(p+1,2)+1 and It(p)=4Cn(p+2,1)+1. Code one is the explicitly reserved F; its coordinate pair (0,0) is disjoint from all three constructors. G and C retain their former distinct residues. The six remaining arithmetic/environment symbols occupy 5,9,13,17,21,25, all outside the three constructor images. Register-source and occurrence details are in cartesian-iterator21.json. The conventional translations need independent review, particularly the construction of the generic pointwise equality contexts above.
For the 16-row right-stability proof replace the zero-test truth representative T by T*=I(F,F) everywhere in its descriptor and in transported pointwise equalities. It is a term in the stable grammar and a theorem by implicational identity. From E(T*,F) the context predicate testing its argument converts this theorem into F. This avoids using right identity of bare numeral zero.
