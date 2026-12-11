# Numerical independence for the 133-state blank table

5 December 2026 UTC. Let H be the existence of a finite halting run of [machine.tm](machine.tm) starting on the two-way all-zero tape at head zero in state zero. Write F for the existence of a finite Gate42.Generated derivation of 2. Use finite sequences of binary rays for traces and finite trees for derivations, with their primitive recursive checks. [Physical simulation](physical.md) and [command execution](dynamics.md) prove H iff F. The direct formalization of the literal equivalence and model constructions has the precise hypotheses in [Result133.lean](lean/Result133.lean). See README.md for verification status. The internal arithmetization and incompleteness arguments here are written mathematics.

## Arithmetic formulas and terms

Use P(x,y)=(x+y)(x+y+1)/2+y, I(x,y)=2P(y,x), E=I+1. In a formula I(x,y) denotes R(x,y), while E(x,y) is the implication with antecedent x and consequent y. At term positions write application f x=I(f,x), associating left. Put

    A=1,  Hx=E(0,x),  Kx=0(Hx),  T(x,y)=Hx y,  w(x,y)=E(x,y).

Hx with an argument is a term, distinct from the sentence H. Set x=c, y=b, u=a, w=w(x,y) and d=T(x w,y w). The literal word gives these formulas in the order printed.

    L   R(d(u y), T(x,y)(u x))
    F   R(a,b) → R(a c, b c)
    K   R(Kc a, c)
    D   R(b,c) → R(T(c,b) a, a)
    G   R(A b a c, b(Hc)(a c))
    X   R(a,b) → R(a,c) → R(b,c)

In all six rows c>0, a,b≥0, and X additionally requires a>0. These are rank a, fixed parameter b and preincremented cache c. There is no inequality relating different fields. The proof rules are exactly the retained rows, the seed 0=I(0,0), and detachment from E(s,t) and s to t. In this section row F and sentence F are distinguished by context. The six numerical expressions are rF through rX in [Gate42.lean](lean/Gate42.lean).

For any relation R evaluate implication E(s,t) by requiring both t>1 and the material implication. The numerical recursion is well founded since E strictly dominates both inputs. Every row implication respects the extra condition. In F and D the left term of the consequent is positive. In X the inner conclusion has second term c>0, and the outer consequent is itself an implication dominating it. Each such positive atom code is at least 2. With the universal relation we now have all the rows true but 3=E(0,1) false, independently of any consistency hypothesis. Detachment preserves truth. This is a statement about the original row system only. The packed walk also carries extra headers H(x) above proved x, potentially including 1 and 3. The header invariant of [dynamics.md](dynamics.md) proves that every observed even number still has an original derivation. The new literal observer accepts exactly 2.

## A pure NF model rules out a halt

Assume Con(NF). Use external first-order completeness, with the ordinary stratified comprehension scheme and full extensionality, to get a nonempty pure model. The construction in the model modules in [lean/](lean/) gives on its elements an extensional application, a constant operation K and an element B with B c d z=c(Kz)(d z). The construction uses the Specker infinity argument, the Frege successor on naturals extended by the identity, homogeneous pairing, graph coding and the stratified Schröder–Bernstein construction of application. Their exact semantic derivations in Lean include the levels for all uses of comprehension. See lean/NFBase145.lean, lean/{Tag,PairGraph,Universe,Basis}.lean. In particular this application represents the stratified functional graphs used next. This is about all elements of a model, including any nonstandard ones.

Let e be the identity element and n any fixed element. Using f one level above z and its output, the graph returning e on f z=z and Kn otherwise is stratified. Abstract twice to get Q with Q(Kx)y=e on equality and Kn on inequality. The constants e and Kn differ by nontriviality. Put Hx=Q(Kx). Say x is the unique preimage of e under f. Define J f=Kx if there is such an x, and f otherwise. The defining condition compares f z to e at the level of z, and the output g of the selector is at the level of f. In the first case require g z=x for all z, in the second g=f. Extensionality gives functionality, and graph realization gives J. See lean/Algebra145.lean.

Then J(Hx)=Kx. Also J never returns e. A constant function differs from e, and f=e would have e itself as unique preimage. Thus J J=J. With C(f,g)=B(Kf)g take A=C(B,B B(KQ)). It satisfies A c t z=c(Hz)(t z). If A=J, compare A J (Hx) y with J J (Hx) y for unequal x,y. The former is y, the latter x. Hence J and A differ.

Assign numerical terms 0 and 1 to J and A respectively. Evaluate even terms by application, valid also at 0 by J J=J. Evaluate odd E(0,x) for positive x by H and E(x,y) for positive x by a witness separating the values of x and y under application when unequal, arbitrary otherwise. Extensionality gives these witnesses externally. The cases are disjoint, leaving E(0,0)=1 for A. Interpret R by equality of the resulting values. This validates G and K by the displayed actions, F and X by equality, D by the diagonal tester. In L, if x,y have equal values, both testers act as identity and u x,u y agree. Otherwise their values at the witness differ and both testers act as the same constant function. The seed is true. By induction every generated formula is true, whereas 2=I(0,1) is false. Thus Con(NF) excludes F and H. No choice principle in NF is used. The proof with the alternate mirrored encoding of terms is Gate42.sound together with Quine.Pure.cascade145.

## A finite universal theory V

Work in classical first-order logic without built-in equality. Take a relation denoted ≡, binary application, a unary operation K, binary h and constants S,Q. Write U(p,q)=Q(Kp)q, e=U(Q,Q), t=U(p,q), w=h(q,p), d=U(p w,q w). Use these universal axioms.

* The relation ≡ is an equivalence and application respects it in both arguments.
* Kx y ≡ x and S c b x ≡ c(Kx)(b x).
* U(p,p)z ≡ z and d(v p) ≡ t(v q).
* For all p,q,z,r, either p≡q or U(p,q)z ≡ U(p,q)r.
* The ground sentence ¬(e≡Ke).

There is no congruence axiom for h. The model just constructed gives a V model with actual equality, S=B, Q as above and h(q,p) any separating witness. The test equation holds by the same two cases as L, and e is the identity. Thus Con(NF) implies Con(V).

## PA proves Ref(V) implies F

Fix classical two-sided LK, with the fixed list of V axioms on the left. Provability uses a single sentence on the right, and Ref(V) uses the empty succedent. These refutations convert to proofs of a fixed absurdity, say (Q≡Q) ∧ ¬(Q≡Q), by right weakening, and back by a cut against its fixed logical refutation. PA checks both conversions. In PA assume ¬F. Define R(x,y) by existence of a numerical derivation of I(x,y). On positive integers write x~y for R(x,y). This relation need not be decidable. By detachment it obeys all the displayed Horn rules.

K applied to 1 gives R(Kx 1,x) for each positive x. X with both premises this edge gives R(x,x). Applying X to an edge and reflexivity at its positive source gives symmetry, and X then gives transitivity on positives. F gives congruence in function position at all positive arguments. This is exactly the domain required. It remains applicable to functions with numerical code zero. The argument of F in the witness step below is strictly positive. For x~y, applying both to w=E(x,y) gives x w~y w. By D both T(x,y) and T(x w,y w) act as identity on positives. Consequently L gives u x~u y for every positive u. This proves argument congruence. The use of D on x,y also accounts for the reversed premise by symmetry.

Set i=T(1,1), j=T(i,i)0. Both are positive, i z~z for positive z and R(j,0) by D. If j~1, X gives R(0,1), contradicting ¬F. Thus the equivalence is proper. Using F on R(j,0) at the positive argument Hx gives j(Hx)~Kx. Here positivity is essential in the argument slot. The derivation still needs D at action argument zero, and X with middle term zero. On positives set

    C(f,g)=A(Kf)g,    u=A C(A,j) (Kj),    S=C(A,u),    Q=A i.

Here u has first argument C(A,j). G and the K law give C(f,g)z~f(g z), then u c~C(c,j), hence S c b x~c(Kx)(b x). Also Q(Kp)q~Hq p=T(q,p). Use h(q,p)=E(q,p). Interchanging x,y to q,p in L now gives precisely d(v p)~t(v q), and D gives the diagonal. We have a proper application congruence with the four unconditional equations. The Lean version in lean/Weak143.lean uses the recursively mirrored coding, sending I(x,y) and E(x,y) to the same constructor of the two mirrored children in reverse order. Zero, one and positivity are preserved. Working directly in the literal coding as above gives the same equations. The direction of L is reversed in the literal, and symmetry on the two positive endpoints recovers the required direction. All uses of F in C, u, S and Q are at positive codes. For example S c b x only needs b>0, and any expression of the form t x is positive for x>0.

### Finite enforcement of the split

Let ≈ be any such proper congruence with these four equations. Below, all equations are modulo ≈. Setting v=Kz in the test equation gives d z=t z. Thus t(v p)=t(v q) for every v. If p w=q w, the action of d is identity by replacing its second input. This replacement uses only application congruence. Hence t acts as identity and taking v=e gives p=q. This proves the designated witness principle. It gives K congruence by comparing Kp and Kq at their witness. Applying d z=t z to Kp,Kq gives U(Kp,Kq)z=U(p,q)z.

Write B(f,g)=S(Kf)g for ordinary composition and define

    G(a)=S B(S,Q) (K(Ka)),
    probe(p,z)=S (G(Kz)(K(Kp))) (KQ).

By the S equation G(a)(Kx)y=U(Kx,Ky)a. Substitution and two applications of the preceding invariance show probe(p,z)y=U(p,y)(Kz)Q. At p this is z. Applying t(v p)=t(v q) with this v gives

    t z = t(t(Kz)Q).

Define Dₜ(x,y) by ∀v, t(v x)≈t(v y). It contains ≈ and (p,q). It is an equivalence and is preserved by a common left function by composition. For a common right argument z, use the context

    B(S(Kv), S S (K(Kz))).

Applied to a it gives K(v(a z)). This follows by the S law twice and S(Kf)(Kg)=K(f g), the latter by the witness principle. Therefore Dₜ(x,y) gives t(K(v(x z)))≈t(K(v(y z))). Apply both sides to Q and then apply t. The last display for t z gives t(v(x z))≈t(v(y z)). Thus Dₜ is an application congruence. The four unconditional equations pass to it by inclusion.

If Dₜ is proper replace ≈ by Dₜ, identifying p,q. If it is universal, retain ≈. In this case take v=e in its definition to obtain t z≈t r for every z,r. Either way the split now holds for this pair, and all earlier splits persist under enlargement. In every proper stage e and Ke differ since identifying them would give x≈e for every x by application. This is the argument in Rising.lean, in particular expand, splitIf, finite, distinct.

Crucially PA can carry this out for a coded finite list of pairs. Represent each extension by prepending its tester t to a list L. Define wrap(L,V,x) by passing down the two equal-length lists of tests and arguments in order, replacing x by t(v x) at each step. The relation at L has the fixed formula

    ∀V of positive entries of length |L|, R(wrap(L,V,x), wrap(L,V,y)).

The empty list gives the base on positives. Splitting off the first argument shows the formula for t::L is exactly Dₜ formed from the formula for L. This is Rising.express. All terms, lists and wrap are primitive recursively evaluated. PA proves by ordinary induction on the number of processed pairs that some list codes a proper congruence satisfying all splits so far. The induction formula has fixed complexity. The proof by cases at each step needs no algorithm deciding properness, no comprehension over relations and no external choice of an infinite chain.

If Ref(V), first-order cut elimination and Herbrand extraction give a finite propositionally unsatisfiable list of ground instances of the matrices. Here this syntactic implication is available in PA. For example use two-sided sequents with atomic initial sequents and multicut. Eliminate a maximal cut rank by height induction with the principal reduction on both premises, using multicut to move past contraction, then induct on the rank. This is ordinary first-order calculus with no arithmetic induction rule in the object derivation. The finite proof trees, capture-free substitutions, eigenvariable renamings and local reductions are arithmetical. In the cut-free proof the assumptions are universal and the succedent empty. Collect the ground matrix occurrences along the branches, combining lists under contraction and branching, and substitute the constant Q for free parameters. Weakening needs no instance. Propositional validity of the resulting sequent follows by induction on the cut-free tree. The normal proof may be very long, but rank and height inductions in PA suffice.

Evaluate the ground terms in the fixed positive numerical operations above. Put every pair of first two arguments requested by a split instance on the finite list. Its final congruence gives a truth assignment to every ground atom in the extracted matrices, consistent on repeated atoms, making every matrix true. Formally PA obtains the finite truth vector by induction over the listed atoms using excluded middle for the fixed relation formula, and verifies the Boolean connectives by syntax induction. This contradicts propositional unsatisfiability. Thus PA proves Ref(V) → F, even for its own proof codes. The infinite union in lean/Chain145.lean is an external model convenience and is unnecessary here.

## PA proves F implies H

Use finite lists for the two binary rays, unary values, instruction sequences, trees and derivations. All addresses, table entries, the guarded scanner conditions and the two startup cuts in [physical.md](physical.md) are fixed numeral checks. PA can check each directly or by composing the checked bounded transitions. The file and command inductions in [dynamics.md](dynamics.md) are arithmetical. In particular the program always has seven real blocks until the successful creation of W. PA proves correctness of this first creation by induction on the constituent positive block lengths. Pair and unpair use the stated nested inductions, and comparison may be re-entered, with at most the original cache plus parameter many surplus-triggered retries. The ten exceptional blocks, one borrowed unit, one virtual MODE and sixty nips are a fixed sequence of commands after transfers. The stack identities, including the change from 49 to 48, are proved symbolically by induction. They require no expansion of the entire initial stack into a numeral.

Induct over the given derivation to compile the detecting word, using the sweep, promotion and reset identities and the known immediate fields. A flag is allowed to terminate a segment early. On the unchecked path serialize the word from terminal 3 and take epoch P(k+3,P(0,k)) for the resulting code k. Stack length and tag determine when the epoch stops. PA proves the residual bound and synchronization by the displayed inequalities and finite inductions. An induction on epoch number tracks the possibly nonzero B, which does not affect the cursor projection. The compiler satisfies its conclusion for arbitrary initial data, so applies after the first command of the selected epoch. The detecting word fits in that command's new stack, forcing a flag by the end of its execution. By finite concatenation and truncation at the first flag, the real machine halts.

These proof operations can all be performed inside PA. For example positive-cursor commands are bounded in number by the incoming cursor. For each of them the rank is bounded by that cursor, and the remaining zero-cursor commands by one plus the ordinary stack length then present. The inner arithmetic loops are bounded recursions with parameters supplied by preceding loops, including induction on the triangular height after the first transfer and on the cache retry bound. The command and proof compilers use only finite tree, list and number recursion. This gives a primitive recursive implementation with arithmetically proved termination and no assumption on the size of a nonstandard proof. It suffices that PA proves the forward implication F → H.

## The interpretation and incompleteness step

There is a fixed interpretation of pure NF in V. Here are the dependencies. Work on representatives modulo ≡. The witness and K-congruence arguments above give extensional application and well-defined K. No further use of h on the quotient is necessary. For a=e and b=Ke put

    C(f,g)=S(Kf)g,    G(z)=S C(S,Q) (K(Kz)),
    F₀=C(S(KQ),S),    W=S C(S,C(F₀,S(K(G(a))))) (G(b)).

By the S and K laws, with L=U(Kx,Ky), we have W(Kx)y=U(L a,L b). See Rising.evalW. If x≠y then Kx≠Ky, so by the split L is constant and the result is the identity e by extensionality. If x=y the result is U(a,b), which is constant and hence distinct from e. The term norm of lean/Calibrate145.lean has value on f,x given by W(Ke)(W(K(f x))x). The inner term is e exactly when f x≠x. Thus the output is e for f x=x and W(Ke)e otherwise, two distinct fixed values. Taking f=Kz tests equality of z,x.

The fixed interpretation uses these values as true and false. An object is a set if it returns only these values. Membership means the second object is a set and returns true at the first. These are first-order definitions on representatives. lean/{Build145,Truth145}.lean prove the stratified abstraction and Boolean comprehension scheme including sethood. The graph-coding tower argument in BT145, PortSets145, PortInf145, Infinity145 proves Frege Infinity. In particular this intermediate structure satisfies NFU with Infinity, allowing nonsets. Its membership alone need not be extensional. For the passage to pure NF use **the fixed public interpretation** NFUCut.Model.dom_isNF in logic/src/NFUInterpretsNFEq.lean of the [177-state archive](SOURCES.md), with nfDom and nfEps, the latter defined in NFUInterpretsNF.lean. The domain uses a constant assignment, membership the slot 103 update. See lean/Names145.lean for the precise ArchiveTransfer premise and [the dependency notes](SOURCES.md) for the source identification. This public mathematical theorem is a dependency. Its full upstream Mathlib verification is not reproduced as part of the local Lean replay.

These fixed formulas compose without parameters. For each standard pure NF axiom its translation is true in every V model by the construction, so first-order completeness gives its proof in V. Equivalently one may use the fixed interpretations directly. Only the finitely many such derivations for the axioms appearing in any proposed standard proof are needed. In particular every actual proof by NF translates to V. Conversely the canonical construction gave Con(NF) → Con(V). This also proves externally H iff NF is inconsistent. If H fails then PA's two implications in the standard integers exclude any V refutation, so V is consistent and hence NF is consistent. For the other direction a consistent NF rules out H by the canonical model.

Use the usual PA arithmetic of natural numbers interpreted in NF by finite cardinals, without AxCount. The precise metatheoretic input here is the ordinary interpretation of PA with standard proof and finite-trace coding for the NF numerical statement. Specker infinity supplies the unbounded finite cardinals, the arithmetic operations are homogeneous there and the arithmetic induction instances are stratified. Compare peano and pa_induction in logic/src/ConNF/NF/NFUArith.lean of the pinned archive, specialized to pure sethood. No identity of the type-raising operation on all natural numbers is used. Composition interprets PA in V. If NF proved ¬H, V would prove that sentence in this very interpretation and hence by the two PA implications would prove Con(V) there.

For specificity the second incompleteness theorem applies to this proof predicate. For V, a consistent finitely axiomatized theory interpreting PA, take □φ to be the interpreted arithmetical formula for existence of a V proof of φ. Each actual V proof is verified by a fixed numeral calculation. Distribution follows by coding concatenation and detachment. For positive introspection use formalized Σ₁ completeness of a fixed finitely axiomatized arithmetic fragment in PA for the particular proof-existence formula. Its numeral verifications translate into V proofs with the same interpreted target by using the fixed V derivations interpreting the fragment's finitely many axioms. Correctness of this syntactic translation follows by PA induction on proof codes, including the congruence and domain conditions of the interpretation. Thus □φ implies □□φ in V. The diagonal lemma in the interpreted arithmetic and Löb's argument exclude a proof of ¬□⊥ if V is consistent. This does not require V to verify its entire interpretation of NF uniformly. Under Con(NF) we have the required Con(V), a contradiction.

Finally fix any standard numeral M. Under Con(NF) the literal machine really runs past M, and its finite prefix through M can be checked by a finite proof in NF. If NF proved that every halting binary 133-working-state blank machine halts by M, instantiation on the literal table and determinism would yield ¬H in NF. Thus **NF proves no such numeral upper bound, including its true value**. For larger state counts add unused states in the ordinary convention. Two-sided unprovability of the particular machine's halting sentence uses the additional assumption of arithmetic Σ₁ soundness to exclude a proof of the false existential H. No stronger soundness hypothesis is used for the numerical conclusion.
