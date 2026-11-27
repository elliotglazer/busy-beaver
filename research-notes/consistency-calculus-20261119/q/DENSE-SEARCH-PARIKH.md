# Dense accepting histories require a polynomial conditional time bound

19 November 2026. Paper result and a concrete alternative search design. No new transition table or state count. The target remains ordinary Con_G(Q) in B=I-Delta0+Omega1. Circuit-tableau halting remains unaccepted.

The new result is an architecture-independent necessary condition, not an impossibility theorem: if B proves the forward ordinary-refutation-to-dense-halting implication for a fixed blank-start deterministic machine, B must also prove a fixed polynomial bound on its accepting time in the refutation's bit length. A finite formula-saturation machine gives a different construction route, with an explicit unresolved logarithmic-width compression obligation below.

## 1. Exact predicate and coding assumptions

Ref(p) is the existing ordinary H_Q/G predicate implemented by ordinary_q_checker.py. It allows all seven Q axioms, the existing equality axioms, unrestricted first-order quantifiers, MP on arbitrary intermediate formulas, GEN, and shared earlier-line references. It is not replaced by a ground, Herbrand, or cut-free predicate.

Use the conservative binary-length and smash extension B# of B. Its functions include 0, successor, addition, multiplication, half, binary length, and x#y=2^(|x||y|). Any further coding functions used below have bounded defining graphs and fixed smash-term bounds. They can be eliminated; no unrestricted exponential or superpolynomial-bit-growth function is introduced. B's bounded induction and the defining smash axioms persist in initial cuts closed under these functions.

Let Dense_M(H) be the fixed ordinary dense finite-history predicate for one literal deterministic machine M on a blank tape. H includes all header fields, its time N, all rows, and a length marker. The transition table is fixed and every individual transition is checked. The header and local checks are bounded formulas; no satisfaction predicate or unbounded existential is hidden in Dense_M. Require the already reviewed elementary coding fact

    B# proves Dense_M(H) -> N(H) <= |H|.

Bundling a finite tuple of history/header codes into one H by Cantor pairing preserves boundedness and polynomial bit length. A nested-history encoding may cost more, but cannot invalidate this lower bound when it really contains every time slice. The sufficient direction in section 3 specifically uses the flat binary dense format already stated in FULL-B-TRACE-BOUNDS.md.

## 2. Necessary term bound, with a cut proof

Suppose

    B# proves forall p (Ref(p) -> exists H Dense_M(H)).                 (1)

Then there is one fixed standard unary term t such that

    B# proves forall p (Ref(p) -> exists H<=t(p) Dense_M(H)).          (2)

Here is the compactness proof, making the assumptions on language explicit. Suppose no such term bound exists. Expand by a constant c and take B# together with Ref(c) and, for every standard unary term t, the sentence

    forall H<=t(c), not Dense_M(H).

Every finite subset is consistent. Finitely many candidate bounds have a single term majorant, for example their sum plus c+2. If the corresponding finite subset were inconsistent, B# would prove (2) for that majorant, contrary to the assumption. Let K model the whole set.

Define an external initial cut

    I = {x in K : x<=t(c) for some standard unary term t}.

This cut contains c. Addition and multiplication are monotone, and smash has monotone term majorants. If finitely many inputs lie in I, applying any named basic function yields a value bounded by another unary term in c. Thus I is closed under successor, addition, multiplication, half, length, and smash, including the witnesses for Omega1. Any auxiliary coding-function symbols are first eliminated or bounded by their fixed majorant terms. Bounded formulas are absolute between I and K. Bounded induction is inherited: a failure below an element of I would have its least counterexample in that bounded interval in K, hence in I. Equivalently, the bounded induction instances can be written with universally quantified endpoints and bounded matrices. Therefore I models B# and Ref(c).

But every H in I lies under one of the listed bounds t(c), so I has no Dense_M witness. Bounded absoluteness transfers that rejection. This contradicts (1). Thus (2) holds.

For every fixed term t of this language, there are fixed standard C,k such that B# proves

    |t(p)| <= C(|p|+1)^k.

This follows by structural induction on t: addition and multiplication add at most a constant or the operand bit lengths; smash multiplies the operand bit lengths and adds one. Half and length do not increase them. Consequently (1) implies a B# theorem

    Ref(p) -> exists H [Dense_M(H) and N(H)<=C(|p|+1)^k].             (3)

The time bound is polynomial in |p|, not in p. The constant and degree depend on the fixed B proof and machine, not on the refutation supplied as p. They are not produced here because no B proof of (1) for a candidate M has been supplied.

This is the Parikh-bounding argument specialized to the two fixed predicates. A primary general statement is Buss, First-Order Proof Theory of Arithmetic, theorem 1.2.7.1; sections 1.3.1 and 1.3.3 discuss the bit-length growth of Omega1/smash terms: https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf . The machine-specific conclusion above is our deduction, not a theorem about a Q machine quoted from that source.

## 3. Equivalent conditional-time target for flat dense histories

For a fixed ordinary binary TM, B can construct its first n steps whenever n is bounded by a fixed polynomial in |p|. Use the interval [-n,n], make halt absorbing while building a prefix, and encode each row with 2n+1 tape bits plus binary head and control fields. The resulting flat prefix has O((n+1)^2+(n+1)log(n+2)) bits. A fixed iterated smash term in p bounds its code when n<=P(|p|). Bounded induction constructs the rows under that common bound. The constant transition table supplies every local equation.

Define HaltWithin_M(n) using this bounded prefix and occurrence of the genuine halt state by time n. Stopping at the first such row produces the required accepting history, rather than adding spurious transitions after halt. Prefix construction itself is unconditional at polynomial n; the implication that a prefix contains halt is the hard assertion.

Hence, for this dense coding, (1) is equivalent at the metatheoretic level to the existence of a fixed standard polynomial P for which B proves

    forall p (Ref(p) -> HaltWithin_M(P(|p|))).                       (4)

The necessary direction is section 2 plus deterministic agreement of prefixes. The sufficient direction constructs the bounded prefix and cuts it at its first halt. For the full intended equivalence one must separately prove

    Dense_M(H) -> exists p Ref(p),                                 (5)

with the exact ordinary G convention. Parikh bounding does not replace that soundness obligation.

This statement is stronger than merely requesting an exponential guard, a small verifier, or a polynomial-bit compressed tableau. It does not prove that no M can satisfy (4). It also does not extract a generic polynomial-time algorithm for finding proofs of arbitrary theorems. Q is fixed, Ref(p) is a conditional premise, and the actual search starts blank without p as input. The requirement is that the same blank computation halt by a polynomial in the length of every hypothetical ordinary refutation, with that conditional guarantee verified in B.

## 4. A concrete alternative: saturate finite formula universes

This design enumerates provable formulas and stores one derivation for each. It does not enumerate complete proof integers. It retains the exact first-order Hilbert rules, including quantified MP intermediates.

Use the existing flat-prefix formula grammar. Serialize a formula field list by gamma coding its length plus one and then each field plus one; add the binary-word length marker. Let b(F) be the number of payload bits. A local axiom certificate is an ordinary G row for rule 0 through 8, containing its conclusion and raw schema annotation but no previous-line references. Use the same gamma serialization and let b(A) be its payload length. Thus the source axioms and capture checks are exactly those already independently reviewed. No equation solver or proof-validity oracle is added.

Phase r performs the following fixed deterministic operations, in lexicographic order within each loop:

1. Generate the at most U=2^(r+1) binary words of payload length at most r. Retain the words that parse as formulas, in their numeric-word order. Call this set F_r. Allocate one active bit and one optional justification record per formula.
2. Enumerate the same bounded word universe as local axiom certificates. Run the existing rule checker with an empty earlier-line list. For each accepted rule-0-through-8 certificate whose conclusion lies in F_r, activate that formula and retain its first certificate.
3. Scan every ordered pair F,G in F_r. If both are active and G is literally Imp(F,K) with K in F_r, activate K. Retain the first two earlier derivation references that justify it.
4. Scan each active F in F_r and each natural variable index i<2^(r+1). If All(i,F) is in F_r, activate it and retain its first GEN justification.
5. Repeat steps 3 and 4 until a complete pass adds nothing. Halt immediately if the distinguished false formula becomes active. Otherwise erase this phase's tables, increment r, and begin again.

Whenever a formula is first activated, append an actual ordinary G row to a derivation list and record its list index. All references therefore point backward. No unproved formula is used to seed the process. Within a pass, newly activated premises may be used later in that same pass, but their row indices remain earlier. This is a least-fixed-point computation on a finite set, not a guessed satisfying assignment.

There are at most U activations and at most U+1 passes. Every accepted local certificate is at most r bits, every stored formula is at most r bits, and backward indices need O(r) bits. Thus the extracted ordinary G derivation has at most U lines and at most

    A(r+1)^a 2^(r+1)

bits, for fixed constants A,a determined by the flat encoder. A repeated conclusion in any given proof can be removed by redirecting later references to its first occurrence, so restricting this extracted proof to distinct conclusions loses no derivability.

The algorithm is explicit enough to give a conventional exponential-in-r resource envelope without a special scheduling oracle. On fixed multitape binary hardware, linear table lookup and sequential storage give a bound A(r+1)^a U^5: at most U passes, U^2 MP/GEN checks per pass, and at most O(U^2 poly(r)) work for parsing, lookup, and justification access. This deliberately loose bound also covers initial enumeration and cleanup. A standard complete-sweep single-tape simulation squares that bound. Replacing a fixed finite tape alphabet by binary blocks costs a further fixed constant. Thus a direct literal implementation has a bound

    Time through phase r <= A'(r+1)^a' 2^(C r)                     (6)

for fixed effectively determined constants. This is a construction-level asymptotic envelope, not a counted transition table or a checked microstep formula. Any eventual literal compiler must fix those constants, its blank initialization, and its simulation proof before a state claim.

Soundness is direct extraction of the appended ordinary G rows, not a semantic consistency surrogate. External completeness follows by taking r large enough for the formulas and local axiom annotations in any ordinary refutation. Within B, the same phase proof is available whenever a supplied bound gives the phase tables and history. In particular, ordinary Ref(p) only gives the immediate width bound r<=|p|+O(1). Substituting that into (6) gives exponential time in |p|, which does not establish the full-B dense implication.

## 5. The exact missing compression lemma

Let NarrowRef(r,z) mean that z is an ordinary G refutation, every conclusion formula and local axiom certificate uses at most r bits in the encodings above, and conclusions do not repeat. MP and GEN are unchanged. No quantified cut is forbidden. The finite-universe argument bounds z's bit length by A(r+1)^a 2^(r+1).

A sufficient new theorem for the proposed construction is: for some fixed c and c0, B proves

    Ref(p) -> exists r,z [r<=c*log2(|p|+2)+c0 and NarrowRef(r,z)].   (NW)

Here floor log2 is binary length minus one where applicable. This is a theorem about compressing the width of an ordinary refutation, not changing its consistency notion. Under NW, U is polynomial in |p|, (6) is polynomial in |p|, and every phase table and dense run fits a fixed smash bound. The explicit finite saturation argument then proves (4). Its derivation-list invariant proves (5). Thus NW plus an exact literal implementation would meet the full-B ordinary-consistency requirement, even though its state count remains wholly unpriced.

NW has not been proved. Ordinary formula DAG sharing alone does not prove it. Naming a large formula by a short index requires a sound definition-and-use mechanism, including its free variables and quantified substitutions; copying a reference does not create the defining formulas in ordinary Q. Likewise, splitting the checker into short local facts cannot independently guess different bits of the same proof object. All uses must refer to one coherent proof word. Ignoring that condition changes the predicate.

This design is not already excluded by the numeric-enumerator cut argument. If r is the first successful formula width, the extracted proof bound only forces the least ordinary refutation length h to obey

    h <= A(r+1)^a 2^(r+1).

That permits r of order log h, and a successful time polynomial in h. The old obstruction required accepting time to exceed every fixed polynomial in h. Neither NW nor its negation follows from that old argument. Formula saturation therefore identifies a distinct, concrete missing mathematical lemma rather than hiding the same numeric enumeration behind another interpreter.

## Status and next bounded task

The Parikh necessary bound and its flat-dense conditional-time characterization are complete paper arguments. The finite formula-saturation algorithm has an explicit ordinary-proof extraction and a conventional resource envelope. Its B-internal forward implication requires the unproved NW compression theorem. No machine meeting the target, no general impossibility result, and no new state count are claimed.

The next useful mathematical test is whether a specific ordinary-Q proof normalization can establish NW while preserving quantified cuts and coherent schema annotations. A proposed normalization should supply the exact definitions for abbreviations and a polynomial-size ordinary G extraction. Merely writing another interpreter, replacing dense histories by CT, or estimating a state count does not discharge this condition.
