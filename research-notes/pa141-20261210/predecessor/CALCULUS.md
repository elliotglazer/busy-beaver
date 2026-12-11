# The short rule and the guarded witness

The language consists of natural numbers. Use the coding in Machine (`MACHINE.md`). In formulas below juxtaposition of labels on the left denotes nested boxes, outermost first. Thus a p means Q(a,p). Write B(s,t) for ¬M(s,t), intended to mean that bit t of s is set. Boolean connectives and diamonds abbreviate their classical definitions in implication and F=1. The target is a theorem of code 1.

## Exact rules

Take theorem 0, modus ponens and generalization of **theorems** at any numerical label. Add the following schemes.

1. For u ≤ d take `((c → u) → d) → ((d → c) → (h → c))`.
2. For unrestricted a,p,q take Fusion(a,p,q). Set b equal to the actual number p in label position.

       ab(¬a p → q) → ((aba q → (q → F)) → p)

3. For d distinct from a and h take Gate(d,a,h). The labels a,h may coincide. Write φ for the formula with number a. Define

       x = M(a,h)                y = M(d,h)             r = d φ
       V = x → d x               P = y → r
       L = ((y → x) → r) → ¬(y → ¬φ)
       Gate = ¬(V → d(P → ¬h L)).

See the definitions above CGB2Proof in [OwnCore](logic/OwnCore.lean). The variables in different schemes are local. In particular the machine emits Fusion(d,c,h) and Gate(c,h,d) with the register names of the machine chapter. There is no additional rule of uniform substitution on already proved numeral codes.

## From this calculus to ordinary PA

Decode all naturals recursively. Use closed truth for 0, falsity for 1,2,3, implication and universal quantification for I and Q, absence of bit h of s for M(s,h), and truth for the unused fourth compound tag. Bit notation stands for the fixed PA graph formula of the reference paper. Choose auxiliaries fresh. Triangular inversion and disjoint residues give unique decoding. Every numerical label of an active constructor is smaller than its resulting code, by the offset and pairing bounds, and the same holds recursively. The underlying bit formula and constants introduce no other free variables. Thus the interpretation of p is independent of the variable named by its own number b.

The first scheme is propositional. For the second suppose p fails at the current values. After arbitrary changes at a then b, restoring a to its old value leaves p false, by that independence. This includes a=b. Thus ¬a p holds everywhere in the ab scope. The outer premise gives ab q. Universal specialization, commutation and contraction give both q and aba q, contradicting the second premise. This argument is a first-order derivation with a fresh copy of the original a value, or equivalently uses the instance ¬p → b¬p and symmetry at a. No truth predicate for PA is used.

For the third scheme, V follows from the label inequalities. In classical logic L is equivalent to

    ((B(a,h) → B(d,h)) ∧ ¬r) ∨ (¬B(d,h) ∧ φ).

The formula r binds d, so its truth at any test h is independent of the value selected for d. Select as output the bits of a satisfying ¬r, plus the original point h if it satisfies ¬r. This makes P true. Wherever ¬r, retention gives the first disjunct of L. Wherever r, the output bit is absent and φ follows by universal specialization at d. When a=h the source has no diagonal bit, since bit i of n implies i<n. Use only the conditional point. This proves P and h L at a d-witness, hence the gate including its negative sign.

For a derivation in PA, save the point by a fresh variable. For distinct a,h, induct up to the value of a on the existence of a number whose bits agree below the current cutoff with the desired filtered bits and vanish above or at the cutoff. Start with zero. Split on the actual filter at the next position. Keep the number or set the digit by adding the corresponding power of two, using division with remainder to preserve all other digits. Every source digit is below the bound. The same set operation, leaving an already present digit alone, handles the point. The induction formula may contain arbitrary parameters and quantifiers. Bound and rename the output slot as in r before this substitution. These are ordinary full induction instances on concrete syntax.

Generalization and detachment translate directly. A derivation of 1 therefore produces an ordinary PA refutation.

## From ordinary reasoning to the calculus

We give a syntactic interpretation, since a merely external consistency comparison would be insufficient. In the following deductions X ≤ Y abbreviates a proved implication, never numerical order except in the explicit side condition of the first scheme.

### Propositional and modal rules

The ordered axiom suffices for the positive classical implicational calculus with theorem 0. For explicit finite templates use the included gb2_luk derivations in OwnCore and the ensuing implicational rules. They give weakening, composition, contraction, Peirce’s law and contextual deduction. Every numerical inequality used in that bootstrap follows from an input inequality, zero or a chain of subterm bounds. The local source uses the actual reversed pairing arguments of I, so the indices can be checked directly. Read a template as instructions for writing a derivation at supplied arguments. Do not substitute through a tested integer inequality.

Put q=0 in fusion. Its outer premise is a theorem by weakening and two generalizations. F positively implies the remaining premise. Thus F implies arbitrary p and classical reasoning with falsity is available.

Whenever ¬a p → q is a theorem, generalize at b then a and detach. The formula now says (aba q → (q → F)) → p. Under ¬p, classical logic therefore forces both targets. This gives both

    ¬p → q,                 ¬p → aba q.

Take q=¬a p. The first conclusion gives a p → p for every a,p. Hence the second conclusion in the general case implies ¬p → a q by deleting first the outer a and then b. This yields the unrestricted theorem rule

    from  ¬a p → q    infer  ¬a q → p.                     (T*)

Its proof needs no prior ability to lift implications. Here is the bootstrap for normality.

* Set q=¬a p in (T*) to obtain ¬a¬a p → p.
* Given X → Y put U=¬a X. Then ¬a U → Y. Use (T*) to obtain ¬a Y → U. This lifts every proved implication through a. Equivalences lift as well.
* Contraposition gives ¬X → a¬a X. Applying it to a negated argument and lifting double negation yields symmetry X → a◇a X. Self-instantiation already gives reflexivity and thus seriality.
* Put Z=¬(a X ∧ a(X → Y)). For either W=X or W=(X → Y), ¬W implies a¬a W and hence a Z by lifting. Thus ¬a Z implies Y. By (T*) get ¬a Y → Z. This is distribution.

Let b now be the code of any refutable formula p, with a proof of ¬p. By self-instantiation ¬a p is a theorem. Lift the equivalence of the inner premise with q. Detachment in fusion gives the path law ab q ≤ aba q for every a,q.

To see precisely what exchange follows, symmetry and its dual give unit and counit for ◇a left adjoint to a on proved implications. In particular ◇a a X ≤ X. A string of diamonds has the reversed string of boxes as right adjoint. Dualizing a uniform box inequality gives the opposite inequality of diamond strings. Right adjoints reverse order, giving the same box inequality with both strings reversed. These are finite deductions by substitution of the desired boxed argument in the uniform law and use of unit and counit. Hence ba ≤ aba also. Applying the latter law after an outer a and deleting a double by self-instantiation gives

    ab ≤ aba ≤ aaba ≤ ba.

Reverse again for the converse. This proves commutation whenever at least one of the two labels is refutable. We do not assume commutation for two distinct unrestricted labels.

### Which labels and substitutions are allowed

Use pure formulas generated by 0, F, incidence atoms, implication and boxes. Obtain V by classical extraction from Gate. It proves persistence of an atom at any wholly absent index. Under symmetry, persistence of X implies persistence of ¬X. Indeed X → a X gives ◇a X → X by the counit. Together with normality, reflexivity and a proof by Boolean cases this propagates vacuity through implication. The constants are settled by their theorem or refutation.

Take two distinct refutable anchors v,u, for instance 1 and I(0,1)=8. Use larger distinct padded contradictions for all ordinary names and spares. In any one deduction we need at most one further index of unrestricted kind. Distinct indices in that list commute. For an index absent altogether, propagate vacuity through each box by this commutation. At any working a choose a fresh refutable b absent from X. Insert b by vacuity under a, apply ab ≤ aba, commute the last two indices and erase b. This proves a X ≤ aa X on these formulas. Its dual and symmetry give persistence for both signs of a boxed formula at its own binder. The same structural argument therefore proves vacuity when the name has **no free occurrence**, allowing local rebinding. Inserting the fresh spare adds only a refutable index. Decoded numerical payloads used below are explicitly built pure formulas.

Witness language abbreviates proof steps. Lift a theorem by generalization and distribution. To carry assumptions into an i-box use their proved implications to their own i-boxes. In particular an i-independent conclusion that follows at an i-witness follows here from existence of that witness, by lifting the pointwise implication and using duality and vacuity. Self-instantiation allows diamond introduction at the present value. None of these operations generalizes an arbitrary undischarged hypothesis.

### First cover, then filter

Take an ordinary source z and a distinct test h. At any output a off both, the gate gives a witness satisfying P and the boxed matrix. At source z the formula of that code is refutable, so the second disjunct of L is impossible. Thus

    ◇a h (B(z,h) → B(a,h)).

This permits an arbitrary superset. It does not presuppose copying.

Let d be a requested ordinary or anchor output off z,h. Let ψ be pure on ordinary and anchor indices, with no free d. Choose fresh a above all indices by padding ¬ψ with pairs of negations. Obtain the preceding cover at a. Its comparison persists under d. At this witness apply Gate(d,a,h). Both φ and r are equivalent to ¬ψ by padding and vacuity, also under the relevant boxes. Consequently P forces inclusion at the current point if ψ. The matrix forces exclusion where ψ fails and retention of covered source members where ψ holds. Compose with the comparison and eliminate a by independence. We have proved

    ◇d ((ψ → B(d,h)) ∧
         h ((B(d,h) → ψ) ∧ ((B(z,h) ∧ ψ) → B(d,h)))).

The only unrestricted index was a, now eliminated. In particular ψ=B(z,h) gives exact copying of an ordinary source at a requested label tested at h. When the two endpoints agree use reflexivity. All later uses can invoke the completed scheme with a separately chosen temporary internal to its proof.

### Interpret ordinary first-order deductions

Use the following definitions, with x,y ordinary labels. The auxiliary instance E(u,x) is allowed. In this display boxes are written explicitly to show rebinding.

    E(x,y) = □v (B(x,v) ↔ B(y,v))
    S(v,x) = ◇u B(v,u) ∧ □u (B(v,u) → E(u,x))
    D(x,y) = ◇v (S(v,x) ∧ B(y,v)).

Interpret identity by E and membership of x in y by D. Quantifiers use the corresponding ordinary label. Anchors are locally bound in translations.

Equality is an equivalence by lifting Boolean logic. At a given v two S witnesses for x,y give E(x,y). Take a u-member by the nonempty clause, compose at u and discharge it by independence. Equality transfers S by transitivity lifted at u. It persists at v even when v occurs bound inside it. Thus it transfers the first argument of D. The boxed comparison transfers the second argument. Replacement follows structurally through arrows and binders, renaming bound names apart, carrying equality under each unaffected binder. This permits repeated ordinary arguments. There is no substitution of an arbitrary raw label inside an atom tested at a different anchor.

For instantiation of an ordinary universal at x by y, take an x-copy of y tested at v. At this witness specialize the universal by self-instantiation, transfer the translated body by replacement and discharge the x witness. Choose the bound name fresh from the desired instance and parameters. Identity instantiation needs no copy. Clean changes of bound name follow by this same copy comparison on the smaller body, in both directions, followed by lifting and vacuity. For example to move a universal from x to fresh y, first take an x-copy of y, use the old universal there, transfer the body and discharge the copy. Then generalize on y carrying the old universal, which is independent of y. Reverse the comparison for the other implication. One can normalize inside out, keeping the old and new slots in parallel. Assumption discharge is by the usual implication deduction on propositional proof lines. To generalize a derived conclusion under independent assumptions, first discharge them, generalize the resulting implication and use their persistence with distribution. This implements ordinary clean first-order deductions, including existential rules by duality. Equivalently use the fresh-name natural deduction templates cited in Transfer (`TRANSFER.md`).

Every ordinary x has a representative at v. First take a u-copy of x at test v. Now use the pointed scheme at output v, test u, with property E(u,x) and any ordinary source off the anchors, for example x. The property is independent of v because v is only bound in it. Inclusion at the current point and the boxed upper clause give S(v,x). Eliminate the u witness since ◇v S(v,x) is independent of u.

For any translated filter θ with parameters, put

    R(v) = ◇j (S(v,j) ∧ θ(j))

at a fresh ordinary j. On S(v,t), this is equivalent to θ(t). Forward use uniqueness up to E and replacement, then discharge j. Backward take a j-copy of t and carry the hypotheses under j. Transfer both S and θ and introduce the diamond.

Given source z and point p, take v representing p. At a fresh ordinary output d apply the pointed scheme with test v and property R(v). For a clean ordinary argument t the result gives

    θ(p) → D(p,d)
    D(t,d) → θ(t)
    D(t,z) ∧ θ(t) → D(t,d).

The first uses the current representative. For the others go to the representative witnessing membership. There use the appropriate direction of the boxed raw comparison and the equivalence for R. Keep the comparison under v by positive introspection and the translated filter by vacuity. Generalize the last two clauses on t, which was fresh from the assumptions except its displayed local hypotheses, now discharged. Introduce the requested existential at d and discharge the original v witness. The entire translated goal is independent of v. This is a first-order pointed existence scheme with equality replacement.

An impossible property gives an empty object. The property “belongs to z or equals p” gives adjunction. For separation intersect the given filter with membership in z in the property itself. Use an arbitrary point for these last separation witnesses. The domain is inhabited. Full parameters are allowed. Nothing requires extensionality, uniqueness of representatives or Foundation as a set axiom. This is exactly the input to the ordinary arithmetic interpretation.
