# The native Q218 proof predicate in bounded arithmetic

27 November 2026. Paper result submitted for independent review. The current machine goal uses a flat explicit history, at most 183 working states and ordinary first-order Q consistency in B = IΔ₀ + Ω₁.

## What the 218-state machine establishes

The archived original has 218 working states, 436 transitions and a positive terminal label 218. Its exact blank computation has an independently reviewed conventional PRA proof. Blank halting is equivalent in PRA to existence of a twelve-field native refutation. Ordinary Q refutations compile to native refutations in PRA. A separate direct consistency proof yields both native consistency and the ordinary consistency biconditional in PRA. The physical proof includes the 128,704-step startup and unbounded source simulation. The 229-state alternate repairs a symmetry-deleted variant. The original 218-state calculus retained the symmetry axiom.

The independently reviewed square-vector result already rules out the forward completeness direction in B for the original HFS halting convention, under its stated assumptions. The result below concerns the *native proof predicate itself*. It uses no HFS or numeric search-order assumption.

## Claim and assumptions

Use the conventional consistent finite-language S₂ presentation of B, ordinary explicit proofs allowing references to previous lines, the exact ordinary G predicate, and the established B theorem that a B refutation implies existence of a G refutation. Let P218(X,1) be the bounded twelve-field predicate of the original machine, with precisely its TEM gate. Then

    B does not prove (exists p Ref_G(p)) -> exists X P218(X,1).

The proof uses the accepted finite-depth proof construction in q/astra62/FINITE-DEPTH.md, with the fixed interpretation and native alias checks given below. Pudlák's Theorem 3.1(1) gives the positive-power lower bound for ordinary finite self-consistency proofs. Parikh's bounding theorem applies to B in its bounded smash presentation. [Pudlák, Incompleteness in the finite domain](https://users.math.cas.cz/~pudlak/inco.pdf) [Buss, First-order proof theory of arithmetic, §§1.2.7, 1.3.1, 4.3.1](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf)

## An all-natural model with polynomial-time operations

Use literal equality. Every natural x has a color c(x) and a list L(x) of key-bit records. For x ≥ 2 its ordinary binary expansion is 1 c wire. For 0 and 1 use color zero and the empty list. Parse wire as a concatenation of records of the form 1^k 0 w b where w is the canonical k-bit binary word for a key and b is a bit. The key zero has the empty word. A malformed wire means an empty list and retains its color. All parsed keys have bit length strictly smaller than |x|. Lookup l(x,u) takes the first matching key and defaults to zero. Set

    R(x,u) = c(x) xor c(u) xor l(x,u).

No key of x equals x. Thus R(x,x)=0 for every x. To construct z from x,y, write the marker, the flipped color of x, a record with key y and bit c(x) xor c(y), and then the full valid record wire of x (empty on parse failure). For u=y the new first record gives R(z,y)=1. For u≠y the old lookup is unchanged, so R(z,u)=1−R(x,u). These equations also cover u=z. The output uses at most |x|+2|y|+5 bits. Parsing, comparison, concatenation and lookup use fixed polynomial time and bounded scan invariants. B proves

    forall x,y exists z forall u (R(z,u) iff (not R(x,u) or u=y)).

The explicit z witnesses this axiom over the entire universe. Taking the original equality predicate as literal equality gives both coordinate congruences and symmetry. This construction avoids the PRA carrier-enumeration function of the historical ranked-map proof.

## Depth of a native formula

In the source, I(a,b)=4J(a,b)=2(a+b)(a+b+1)+4b for Cantor J. Implications use I, quantifiers use I(body,label)+2, relation atoms add one and equality atoms add three. Code 0 has truth value true, code 1 false. Other non-atomic codes descend into the displayed formula children. If a child v≥1, its parent A satisfies A≥2v². Hence |A|≥2|v|. For child zero the next node is terminal. With atomic truth for code 0, every semantic path has at most 1+floor(log₂(max(1,|A|))) connective steps. This estimate uses binary lengths, including |0|=0. Variable-label subfields of atoms do not count as formula children.

A row of P218 uses width w≥4, n≥1 rows, radix b=2^w, and W=2^[w(4+12n)] with W≤(X+1)^13. Thus both w and n are O(|X|+1). Row conclusions A<b have |A|≤w. These inequalities follow from the supplied witnesses inside B. They allow the same fixed bound for every row, including the selected root0 if it precedes the last row.

## Short proofs of finite native consistency

For each standard s construct a B proof excluding all native refutations of at most s bits. Its total ordinary proof length is polynomial in log(s+2). Set fixed numeral bounds d=O(log(s+2)) for formula depth and m=O(s+1) for row count as above. As in FINITE-DEPTH.md use signed evaluation states. A state holds a native code, a signed polarity and a finite assignment list with zero default. Constant 0 is true and 1 false. At other atoms evaluate literal equality or the displayed relation on the two label lookups. Implication and universal steps use exactly the positive/negative evaluation moves of the archived proof. The fixed transition graph needs bounded inverse Cantor pairing, register lookups and the bounded relation computation. These have B-provable totality. A stage-j game predicate has just one copy of the previous-stage formula, so its expanded ordinary formula length is polynomial in j. Unfolding the previous stage and reusing the preceding universal lemmas by line reference gives polynomial-size proofs of compositionality, stability and duality. One can use |A|≤2^j as the height guard for positive children; zero and both atoms use persistence at every stage. Binary numerals for the bounds 2^j occupy O(j) symbols. An extra round covers the terminal and small-code cases.

For assignments with identical lookup functions, truth agrees. Prove this externally at each height through d, by the atom equations, connective clauses and closure of pointwise agreement under update. Re-updating one variable and swapping two distinct updates therefore give the usual quantifier laws. Both exceptional numerical aliases hold in this model. I(0,0) has truth true, matching true implies true. R(0,0) as a formula is code 1, matching the false diagonal at the assigned value of label 0. No well-formedness restriction is placed on native formulas.

Each primitive row preserves validity under all assignments. H1 uses the redundant outer existential over a variable already bound by the inner universal, then universal instantiation. H2 commutes universals. H3 and H4 use the two congruences. H5 uses the value at b as the equality witness, including the coinciding-label case. H6 is universal distribution, SYM is symmetry, and R8 is its fixed classical tautology. For GATE, assign the explicit CADJ witness to z=E(a,b) and quantify at t=R(a,b). Numerically z,t are distinct and exceed a,b. Equality and membership vacuity use h distinct from a,b, exactly as in the gate guard. The native TEM order joins the three valid components. Propagate the two paid aliases through these fixed-size contexts. This is the semantic version of the row-by-row source proof in native-decoder-and-rule-proof-v1.txt. Any depth slack needed for a displayed constructor context is constant since the heads are fixed. Primitive formula arguments either occur in the displayed expression or as numerical label/annotation fields bounded by the radix. MP uses the literal I comparison; GEN uses validity at every updated assignment. Equality is ordinary equality on all natural values.

For an alleged proof X, write Φ(i) for validity of every row below min(i,n), with all packet parameters held fixed. The local steps prove Φ(i)→Φ(i+1), including i≥n. Validity is unbounded. For each standard j up to ceil(log₂(m+1)), derive the ordinary lemma ∀a(Φ(a)→Φ(a+2^j)) using two instances of the previous lemma. Shared lines avoid copying its entire proof. This reaches the selected root0, whose code 1 is false for every assignment. Row count and depth guards are derived directly from bounded packet arithmetic above. The external construction takes polynomial length in d+log(m+2). There is no truth induction axiom in B and no proof of uniform unrestricted native soundness in this argument.

## Contradiction and scope

If B proved the claimed implication, compose it with ordinary B-to-G refutability. Since P218 has a bounded matrix, Parikh's theorem would give a fixed polynomial P and a B proof that every self-refutation u yields a valid X with |X|≤P(|u|+2). For each standard n combine that fixed proof with finite native consistency at s=P(n+2). The specialization and binary numeral arithmetic take polynomial length in log(n+2). The result would be an ordinary B proof of finite self-consistency through n bits of polynomial length in log(n+2), contradicting the positive-power lower bound.

Consequently, a proof of full B equivalence for flat Q218 cannot proceed by showing both ordinary refutation implies flat halt and flat halt implies existence of an original P218 packet, under the stated assumptions. The companion FLAT-EXTRACTION.md supplies a bounded construction from the exact physical history to that packet. Taken together, the two arguments exclude forward completeness of the original Q218 with an ordinary flat explicit history, subject to independent review. The construction uses the actual physical table, source protocol and native rule set. It gives no state lower bound for new machines.

The original composition source is lanes/integration/q218-source-refutation-extraction/blank-machine-composition-v1.txt under the k215-optimization archive. The independent record is review/q218-blank-composition-independent-accepted-20261119.json. The exact native decoder is lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/native-decoder-and-rule-proof-v1.txt. See the accompanying receipt for source hashes and finite checks.
