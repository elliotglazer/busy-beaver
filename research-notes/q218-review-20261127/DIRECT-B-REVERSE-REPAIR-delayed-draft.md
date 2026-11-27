# Direct ordinary-B proof repair for the reverse implication

27 November 2026. This is an additive paper proof proposal, independently checked at the mathematical-source level by q218_review. It follows HISTORICAL-REVERSE-CORRECTION.md and does not reinterpret that historical PRA source as an already proved B theorem. No machine table, numerical supplier bank, Lean proof or executable instance of this new translator is supplied here. Peer review of the new argument remains appropriate.

## Exact statement

Let B be I-Delta0+Omega1, with the conservative finite-language expansion B# described in B-PRESENTATION.md. Its conventional full S2=T2 presentation uses the entire bounded-induction scheme. It is not the finitely axiomatized fragment S1_2.

Let P_flatFour(X,1) be the twelve-field shared-row proof predicate with the new dominant raw pair, heads 1-9 in the exact Q218 TEM order, and the additional head

    head10: c=u=0, conclusion=I(Q(a,b),Q(a,Q(a,b))).

Head9 retains its numerical guard. The unguarded R8 lemma is a derived theorem, not another primitive head. All fixed-depth raw-constructor evaluations in RuleOK use their bounded arithmetic graphs. Earlier references, zero padding, nonunique possible width witnesses, and selected root0 have their original meanings.

The proposed repaired comparison is

    B proves P_flatFour(X,1) -> exists q Ref_G(Q,q).

Ref_G is the campaign's ordinary unrestricted Hilbert proof predicate. The repair constructs an ordinary B# refutation and then uses the B-internal ordinary consistency comparison. It does not claim a polynomial-time Q-refutation printer. It is independent of the forward ordinary-Q compiler and of blank-machine search coverage.

## A fixed bank of ordinary B proofs

Use the explicit all-natural CADJ relation already reviewed in REVIEW.md. A number at least 2 consists of a leading marker, a color bit and a record wire. Each record has the form 1^k 0 w b, with w the canonical k-bit encoding of its key. Values 0 and 1 have color zero and empty wire. A malformed entire wire has empty lookup but keeps its parsed color. Lookup uses the first matching key and defaults to zero.

Write rho(x,u) for color(x) xor color(u) xor lookup(x,u). The fixed bounded arithmetic definition is expanded in ordinary proof endpoints. Every valid key is shorter than its owner. Consequently B proves irreflexivity. Given x,y, flip x's color, prepend a record for y with bit color(x) xor color(y), and retain x's wire only when that wire is valid. This construction proves in B

    forall x,y exists z forall u,
      rho(z,u) iff (not rho(x,u) or u=y).

For valid wires z is longer than x and y. For malformed x the old lookup is identically zero; no claim z>x is needed. These two cases prove the identity, including u=z. The witness uses at most |x|+2|y|+O(1) bits. The record scans and append operation have explicit bounded-prefix invariants, and fixed Omega1 capacity pays for their arrays.

Fix ordinary B# proofs of this theorem and irreflexivity. Equality is literal arithmetic equality, so substitution in the fixed rho formula supplies both congruences. These are finitely many standard proof objects. They may be represented by their constructive proof recipes as nonuniform constants for the paper theorem. No assertion that B reflects an arbitrary PRA proof is used. Their numerical expansions and an executable bank remain separate deliverables.

They can be chosen directly as ordinary full-S2 proofs. This avoids assuming that an arbitrary incoming proof in some other B presentation has already been feasibly converted to S2. The emitted proof is an ordinary proof in that agreed conservative presentation of the same B.

## A hygienic total formula decoder

For a valid width witness of X, choose one auxiliary-name base H larger than every raw label appearing in its fields or decoded subfields. The raw pair dominates its children, so a power-of-two bound supplied by the width witness suffices. Increase it by a fixed amount for the fixed model proof bank. H has O(|X|+1) bits. All bound variables introduced inside expanded rho and all temporary logical-template variables are renamed above H. Native label i always denotes the ordinary variable with index i+1. The same H is used throughout this translation.

Define D_H(0)=Top, where Top is F->F, and D_H(1)=F. For every other raw number, inspect its residue modulo 4 and the partial inverse of the new pair. An invalid pair decodes to Top. On a valid pair,

    D_H(I(a,b)) = D_H(a)->D_H(b), except I(0,0)=0;
    D_H(Q(x,A)) = forall v_(x+1) D_H(A);
    D_H(R(a,b)) = rho(v_(a+1),v_(b+1)), except R(0,0)=1;
    D_H(E(a,b)) = (v_(a+1)=v_(b+1)).

Atom operands are variable labels, not recursively decoded formula children. Malformed descendants are allowed and decode to Top. The constructors themselves retain arbitrary raw operands, so an actual I/Q/R/E construction always has the intended inverse apart from the two stated 00 aliases.

The two directions of the I alias are fixed propositional proofs between Top and Top->Top. The R alias has a proof from F to rho(v1,v1) by explosion and a proof in the other direction by the fixed irreflexivity theorem. E and Q decode literally. Congruence through implication and quantification propagates these paid arrows through each fixed axiom expression. There is no unproved numerical rewrite rule.

The raw prefix pair makes the sum of the child bit lengths smaller than the parent's bit length by a fixed positive amount, outside the 00 leaves. Therefore an expanded formula tree has O(|A|+1) nodes. Variable indices have O(|A|+|H|+1) bits and rho has fixed syntax. A decoded formula from X has O((|X|+1)^2) printed bits. No unfolding of a shared formula DAG is hidden here.

## Exact native rows become ordinary B proof rows

For each native row retain an earlier-line pointer to a proof of its D_H conclusion. Use only ordinary shared proof lines and cuts or Hilbert modus ponens. No semantic induction or global truth definition enters this invariant.

H1 is the logical schema (exists x forall x A)->A over a nonempty domain. The outer x is vacuous in forall x A; after eliminating that existential, specialize the universal at x. H2 commutes two universal quantifiers, including equal labels. H3 in stored order (a,b,c) is rho(a,b)->(a=c)->rho(c,b). H4 is (a=b)->rho(c,a)->rho(c,b). They follow by equality substitution in the fixed rho formula. H5 is exists a (b=a), by equality reflexivity with witness b. H6 is universal distribution with the native antecedent order. Head7 is equality symmetry.

Head9 is the classical propositional schema

    ((C->V)->A)->((A->C)->(B->C)).

Its native guard is checked on intake, but its ordinary proof does not depend on numerical order. The independently replayed 13-row derived R8 schema is one usable proof. Head10 Four is the logical theorem forall x A -> forall x forall x A. Its proof specializes the added vacuous binder; it introduces no new arithmetic axiom.

Head8 uses exactly the Q218 TEM gate. Write z=E(a,b) and t=R(a,b) as numerical labels. Raw-pair dominance gives z,t>a,b and z=t+2. Instantiate the fixed CADJ theorem at the ordinary variables a+1,b+1. Its existential witness proves the exact two-way CADJ matrix at labels z+1,t+1, in the native order. The checked guard c!=a,b proves the equality and rho vacuities at c+1. Compose these three theorems into

    N(I(CADJ(a,b),I(Ev(a,b,c),N(Mv(a,b,c))))).

Finally apply the fixed constructor comparisons. The Q219 EMT order is never substituted. The model proof gives the existential witness directly; no unproved Skolem-function symbol is added to the output language. The hygienic H prevents capture by the internal rho definition.

MP consumes D_H(I(A,B)), its paid forward comparison, and the existing proof of D_H(A). GEN applies ordinary generalization to a closed derivation, allowing free variables in its conclusion. The fixed arithmetic assumptions are axioms or closed theorem roots. No open native assumptions are present. Decode Q literally to get the exact target row.

Select root0. It need not be the last row. When its numerical conclusion is 1, its translated conclusion is literal F. To require a last-row endpoint, append the logical identity F->F and one MP using the stored root. This adds constant work and keeps all references earlier.

## Size, totality and the B invariant

The supplied valid width witness has O(|X|+1) bits in each field and O(|X|+1) rows. It is used by existential elimination. There is no scan through the numerical box (X+1)^13. Decoding a raw pair is a bounded bit scan. Formula decoding uses an explicit work stack with a node budget proportional to the input bit length.

Each native head has fixed expression depth and consumes a fixed logical template or a renamed instance of the fixed model bank. Capture avoidance, equality congruence for the fixed rho, and constructor-comparison propagation scan at most the displayed decoded formulas. The input has polynomially many such syntax nodes. Earlier proof roots are shared; previous derivations are not recopied when a new row uses them.

One can use deliberately loose bounds of C(n+1)^8 working/output bits and C(n+1)^32 bit steps, n=|X|+2. The finite bank is absorbed in the fixed constant C. The bound follows from a loop over at most n rows, scans over O(n^2)-bit formulas and a fixed number of template expansions at each head; even an array implementation using linear searches and copying fits these bounds. A literal trace fits C'(n+1)^40 bits. A fixed iterate of Omega1 supplies the packing capacity.

The bounded invariant says that the already emitted ordinary rows pass their actual local proof checker, and that each processed native row's stored root has endpoint D_H of that row's conclusion. It also bounds the syntax work stack, renamed variables, row map and output prefix. The initialization verifies the fixed model bank. The preceding row cases prove the successor invariant. B's bounded induction therefore proves existence of the ordinary B# refutation from every supplied valid P_flatFour packet. This is proof construction, not reflection.

The constants above are paper bounds for a specified slow array procedure, not measured performance or a machine-state count. Materializing that procedure would need its own executable test and independent code review.

## Matching the ordinary Q proof predicate

The external input used here is Buss's stated internal theorem in section 4.3.1 of First-Order Proof Theory of Arithmetic, 1998, printed p.139, PDF page 61:

    I-Delta0+Omega1 proves Con(Q) -> Con(S2).

https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=61

These are ordinary consistency predicates. Section 4.2 separately defines bounded, rank-restricted and free-cut-free consistency. This repair uses none of those replacements. Section 2.1.1, printed pp.114-116, describes binary variable indices and sequences of sequents referring to earlier sequents. It therefore permits exactly the proof-line sharing needed by the construction. Section 1.1's seven Q axioms have the same successor, addition, multiplication and predecessor orientation as the campaign's G verifier. No arithmetic-strength change is needed.

For clarity, the feasible presentation transport is as follows. Translate a sequent Gamma=>Delta to the implication from the ordered conjunction of Gamma to the ordered disjunction of Delta. Empty conjunction is Top and empty disjunction F. Use the usual fixed definitions of conjunction, disjunction, existential quantification and negation in the G language F,Eq,I,All. Bound and free names are alpha-renamed on explicit syntax, with binary fresh indices.

Retain a root map for earlier sequents. Structural rules use ordered-conjunction projection and ordered-disjunction injection; their rearrangements scan the displayed contexts. The propositional rules use fixed classical templates. The universal and existential rules use ordinary unrestricted UI, QK, V and GEN after the eigenvariable check. Equality replacement is derived by structural induction on the displayed term or formula using the six closed EQ axioms, implication congruence and quantifier congruence. Cut is translated by propositional composition using the two earlier roots. It is retained, not eliminated. The empty endsequent gives Top->F; append Top and MP.

Each new sequent needs polynomially many local syntax/template operations in the whole printed input length. There is no proof-tree expansion. The same bounded-prefix invariant and fixed Omega1 capacity prove correctness of this string/row conversion in B. In the opposite direction each Hilbert schema has a fixed sequent template; MP is a cut and GEN a universal-right step. Formula framing and binary name conversion are bounded scans. Thus B proves equivalence between the campaign's ordinary G refutability of Q and the ordinary Q refutability used in the cited theorem.

For B itself, the output above is already in the conventional full-S2 proof presentation of the agreed conservative B#. Full bounded IND and bounded PIND schemes have the usual schematic conversions; the finite model bank can be selected in that presentation before any input is processed. The statement about this output therefore does not rely on a cut-elimination theorem, external equiconsistency alone or a change to S1_2.

Contrapose the cited internal comparison and compose the ordinary-Q presentation conversion. From the constructed ordinary B# refutation, B obtains existence of an ordinary G refutation of Q. This establishes the proposed reverse implication at the stated paper level. The existential use of the comparison is sufficient; no particular Q witness or uniform polynomial witness extractor is asserted.

## Dependencies and limits

The new native calculus and raw pair are the baseline agent's P_flatFour, not the original Cantor P218. The historical native-decoder source is pinned in HISTORICAL-REVERSE-CORRECTION.md, SHA256 3542bb38a64ca1fc238664d8f9c779f3adfe4fce814186190da4e275964666b9. The exact campaign ordinary-Q verifier source is ordinary-q-flat-verifier.py, SHA256 25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284. Its test caps are not mathematical proof restrictions.

The model theorem and source arguments are conventional paper proofs. The finite bank and the new reverse translator have not been numerically emitted. This note does not prove the forward compiler, short accepting blank-search coverage, or any <=218-state allocation. Those remain separate obligations even if this reverse comparison is accepted.
