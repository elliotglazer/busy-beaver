# PA184 over elementary arithmetic with ordinary PA consistency

29 November 2026. This paper addendum sharpens the metatheory of the [PA184 numerical determination proof](SEFA-PA184.md). Write E for EFA, F for the pinned Foundation proof predicate of full PA, H for a literal first blank-tape halt of PA184, and V(b) for the step-count assertion BB(184)=b. All proof assertions below use actual proof objects, unrestricted cuts and the designated singleton end sequent.

## Result

With the source contracts and flat proof constructions of the [PA184 release](../../pa184-20261127/protocol-a-3.0/pa184-pra.tex),

    E proves Con_F(PA) iff there are no b,d with Proof_F(d, V(numeral(b))).

In particular E + Con_F(PA) proves, uniformly in b, that PA has no proof of the exact numeral value. The same forward implication holds for a numeral upper bound. The argument also yields E |- H implies Prov_F(false). The proof uses the release's opposite implication only as a fixed theorem inside PA. It leaves open the uniform ordinary-refutation-to-halting map in E.

## Where exponentiation enters the literal code

In the [pinned Foundation proof constructors](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/PA196/vendor/Foundation/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Proof/Basic.lean), a proof node has code one plus a right-associated tuple. The first two fields are its end sequent s and tag. The remaining fields are as follows.

| Tag | Payload after the tag |
|---|---|
| 0, identity | p |
| 1, truth | 0 |
| 2, conjunction | p, q, left proof, right proof |
| 3, disjunction | p, q, child proof |
| 4, universal | p, child proof |
| 5, existential | p, t, child proof |
| 6, weakening | child proof |
| 7, shift | child proof |
| 8, cut | p, left proof, right proof |
| 9, theory axiom | p |

Every tuple uses square pairing B(x,y), bounded by (x+y+2)^2. Term and formula constructors and their argument-vector cons cells also use fixed-size tuples, tags and successors. A context is different: its literal code is the sum of 2^p over its distinct *formula codes* p. The singleton end marker is a context of this same kind. There is no proof constructor that inserts a child derivation as an occupied bit in its parent. The HFS set used to certify the checker's fixed-point computation is separate from the derivation being constructed.

## A bound in the size of the flat sequent proof

Use the existing [flat emitter and its size estimate](SEFA-PA184.md#3-a-size-bound-for-ordinary-deductions). At its output take U at least 4, the number of sequent proof positions, maximum flat term/formula constructor depth, and the maximum numerical label and numeral payload. Include all context members and instantiated principals used by weakening, cut, shift, binder opening and object-theoretic induction. Any fixed context checks requiring an additional term or formula can be included in this flat pass. For a supplied first halt of length t, U is bounded by a fixed elementary function of t. In particular the reverse command decoder uses the live trace as an operand bound at every command boundary. The front end expands each positive native code by strict descent, fills fixed ordinary bit-induction templates, and refers to previous proof lines. Shared premises can be unfolded before the signed sequent translation. Its shift only increments indices and its substitution inserts the supplied term once per affected occurrence. The closure over parameter indices is costed in the maximum index, including gaps. The earlier flat estimate explicitly includes these operations and permits an elementary increase of U. All subsequent bounds refer to this *finished* flat output, not a source tree before these transformations.

Let ell(x) be the bit length of x, with ell(0)=1. There is a fixed integer K at least 2, depending only on the pinned constructor grammar, such that for every term, vector, formula or proof tuple constructor with field lengths at most m, its result has length at most K(m+1). Indeed one square pairing has length at most 2m+O(1), and the maximum number of pairings and successors in a single constructor is fixed. The finitely many tags and language constants can be absorbed by increasing K. Put c=2K, enlarged for that fixed vocabulary. Compute in three passes, retaining the ordinary flat proof positions.

1. **Term and formula codes.** For a syntax height j, including vector cons cells, every code has bit length at most c^(j+1)(U+2). Increase U by a fixed factor to count vector cells if depth was initially measured using only logical constructors. Thus all formula and term codes are smaller than A=2^[c^(U+2)(U+2)].
2. **End-sequent masks.** Form masks from the attached lists of formula codes, inserting an occupied bit only once. Every formula code is below A. Hence each mask is smaller than 2^A and its bit length is at most A. This stays true for every shifted context: shift acts on its member formulas, whose images were included in the first pass. A cut at formula p adds bit p or the bit of its syntactic negation. Its two child proof codes are independent of the bit positions used here.
3. **Derivation codes.** With M=A+U+10, all non-child fields have length at most M. At proof height j the tuple estimate gives length at most c^(j+1)(M+1). In particular the numeric root is smaller than 2^[c^(U+2)(A+U+11)]. The number of exponentials is fixed, including at nonstandard U. For example this is bounded by a triple exponential in C(U+2) for a sufficiently large absolute C. The three levels are measured from the already expanded parameter U. They are not a claim of three levels from the original halt time.

The height inequalities follow by bounded induction in E with the final bounds as parameters. The number of rows is at most U. A rectangular array of at most U records of the largest bit width above can be stored by ordinary radix coding, still within an elementary bound in U. Alternatively use flat word offsets in the intermediate table. No certificate produced during proof recognition is inserted as a proof field. All calculations concern the numerical code returned by the pinned constructor, with no change to its representation.

## Recognizing and using the returned code in E

The existing [peer examination of the literal checker](../pa-peer/REVERSE-FOUNDATION-REVIEW.md) separates its direct syntax values from its graph certificates. We use the following bounds on a *supplied numeric proof d*, including d produced by the third pass. Its subproofs are smaller by tuple projection. Direct negation and shifts preserve shape; variable labels grow by depth; a protected substitution only traverses the original syntax at that call. Argument vectors accumulate one lifted prefix per original binder. Unfoldings of a given paired syntax tree have at most exponentially many positions in its numeric input, and constructors of bounded arity remain polynomial pairings. The required actual direct values are therefore elementary in the supplied arguments. Shifted sets use one mask over the computed image formulas. The PA axiom test scans m,b up to p and k up to the direct result h of substitution, including the actual witnesses for the induction schema.

For the positive graph wrappers, a topologically ordered list of direct records with maximum A' and dependency depth D needs stages at most A'+D+1 by the source's stage recurrence. A round mask at j has value below 2^j for positive j. Coding a list of such masks at pair indices B(i,L_i) adds a fixed number of exponentials. At an arbitrary supplied stage take a uniform elementary cap for the lower-level scans there. The order of graph definitions is fixed; their certificates do not become inputs to the next proof constructor or the next round's output value. The same direct tests validate the universal guarded graphs. Bounded induction, with these elementary caps, verifies the flag table up to d and its agreement with the two polarities of the literal graph. The actual proof condition additionally checks the end mask. This explains why the proof-local invariants in the earlier paper, stated there inside SEFA, already run in E once the root exists. The source-level graph identification and fixed arithmetic deductions are inherited mathematical inputs.

For the final numerical argument fix PA's proof that absence of a PA184 halt implies Con_F(PA), supplied by the PRA release. Under Con_F(PA) the reverse printer just proved excludes all complete first halts. Given b, E produces the flat b-step surviving rectangle and an ordinary PA proof of its correct finite computation. Simulation, checking a fixed bounded predicate on numerals, and emitting the corresponding proofs are elementary in the numerical inputs; binary numerals may first be expanded to unary. The same three-pass encoding puts the flat deduction into Foundation. A supplied Foundation proof of V(b) can be used directly as a proof subtree, or unfolded and read as a flat tree with at most 2^(d+1) positions. With the finite prefix theorem and determinism the upper bound in V(b) yields a Foundation proof of nonhalting, hence of Con_F(PA).

Finally E verifies the syntactic implication Prov_F(Con_F(PA)) implies Prov_F(false). For specificity choose the fixed diagonal G for this ordinary provability predicate. PA proves Con_F(PA) implies G, and G implies the negation of Prov_F(G). From a proof of consistency obtain a literal proof e of G. The elementary test for e with the singleton G end is verified on numerals by the usual fixed-formula computation printer. Inside PA append its fixed graph-identification theorem and existential introduction to obtain a proof of Prov_F(G). The other fixed implication supplies its negation. All proof splices, including reifying e as a numeral, use only a fixed number of passes of the elementary emitter in their incoming data. This gives an actual refutation uniformly in the input proof. Con_F(PA) rules it out. In the converse direction a refutation yields a proof of V(0) by explosion. These deductions use ordinary consistency alone.

## Evidence and scope

I checked the ten constructor declarations against the pinned Git blob and verified its SHA-256 against the independent release manifest. I reran the 184-state table verifier: 368 rows, 6,776 window cases, 58 engine rows, startup after 44,181 steps, and table SHA-256 8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197. These checks establish the constructor formats and the existing machine receipt. The new proof is the three-pass size bound and its use with the published extraction and checker arguments. It has no independent review or end-to-end EFA formalization at this date.
