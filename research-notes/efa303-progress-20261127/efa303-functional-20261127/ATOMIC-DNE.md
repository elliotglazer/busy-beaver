# An elementary restriction of classical logic in the frozen EFA1 proof system

Status: a proved source-level logical translation with checked literal proof fixtures. This is an incremental forward result, not the ordinary-EFA1-to-C refutation transport OC. The exact 303-state machine, raw calculus, ordinary arithmetic axioms, and full-history conventions are unchanged.

## 1. Exact endpoint

Let E_at have every frozen EFA1 constructor and arithmetic/induction axiom, except that its `dne A` constructor is permitted only when A is an equality or strict-order atom. There is a proof transformer J preserving the final formula, with one elementary bound on the printed proof code, such that EFA proves:

    EFA1Proof(p,A) -> E_atProof(J(p),A).

The converse is inclusion. This result concerns the literal formula language falsum, equality, strict order, implication, and named universal quantification. In this language the usual existential and disjunction abbreviations are negative encodings. We do not infer intuitionistic atomic decidability from those abbreviations.

The copied definition reference is Meaning.lean SHA256 7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe, and the list/token conventions are PREDICATES.md SHA256 ca008d28bbb9e6fc9268cfa671c842d5141688238a07c98e1c226b4fca57ad39 in ../efa303-internal-20261127. A conclusion need not be falsum for this local proof translation; applying it to falsum gives the corresponding refutation translation.

## 2. Stability templates

Write not A for A -> falsum, NN A for not(not A), and St(A) for NN A -> A. The generic printer follows only the consequent/universal-body spine of A.

* Atom: use the permitted atomic DNE constructor itself.
* Falsum: from n:NN falsum and the identity falsum -> falsum, MP gives falsum. Discharge n.
* Implication A -> B: assume n:NN(A -> B), a:A, and bbar:not B. Assuming f:A -> B, the two applications f(a) and bbar(f(a)) yield falsum. Discharging f gives not(A -> B); applying n gives falsum. Discharging bbar gives NN B. The already produced St(B) gives B. Discharge a and n. St(A) is not used.
* Universal all i A: assume n:NN(all i A) and abar:not A. Assuming c:all i A, instantiate at var i to get A, then apply abar. Discharge c and apply n, obtaining falsum. Discharge abar, use the produced St(A), and discharge n, obtaining n -> A. Generalize i to all i (n -> A), then use the literal `exportImp i n A` axiom and MP. Its side condition holds because i is not free in n=NN(all i A).

In the universal case substitution of var i for free occurrences of i in A is literally the identity, even with repeated binder names. At a binder of the same name the frozen substitution stops; at any different binder no capture can occur because that binder is not i. The absent-variable stop also returns the unchanged body. This is a bounded structural identity, not alpha conversion.

The compiler's use of assumption discharge is confined to the fixed propositional templates. Its three cases are: derive h -> h with K/S/MP; for a preserved axiom/theorem f use f and K to derive h -> f; for MP use S to combine h -> (a -> f) and h -> a. No discharge step crosses GEN. Thus no eigenvariable side condition is hidden inside the deduction theorem. GEN occurs only after n has been discharged.

The `given` and `hyp` records in local construction are compiler instructions. Every `hyp` is discharged. Every `given` is replaced by an already existing global line reference. Neither occurs in the final literal proof. The final proof uses only frozen K, S, atomic DNE, instantiate, exportImp, MP and GEN. It uses no new logical axiom or rule.

## 3. Bound and EFA verification

For a formula with n printed syntax fields, the spine has length at most n. The final added line counts are 23 for falsum, one for an atom, 639 for an implication block, and 216 for a universal block. The latter counts remove one `given` record from the local blocks, whose measured counts are 640 and 217. Hence at most 640(n+1) lines suffice.

Every block is built by at most four passes of the fixed propositional discharge transform on a constant-size initial skeleton. A discharge pass increases any displayed formula's syntax size by at most six times its previous size plus six times the discharged hypothesis size. Before those passes, the formulas have size at most 16(n+1); there are at most 16 initial records. The conservative bound 2^24(n+1) therefore covers every formula and constructor-formula argument in a block. No term or variable label is invented other than the already present `var i` in the universal template. The new references have size at most the resulting line count.

Let m be the full printed bitlength of an input ordinary proof, including constructor arguments. Copy its non-DNE lines in order, changing only their earlier proof references. Replace each DNE(A) by the corresponding stability proof. The template for A depends only on A; all its premises are emitted as actual theorem lines. Append the other input constructors unchanged. In particular ordinary induction, arithmetic, Leibniz and their exact successful substitutions remain unchanged. Update MP and GEN references using the accumulated old-line-to-new-line map. This gives at most 640(m+1)^2 lines. Each output field is either copied, occurs in one of the preceding fixed template constructions, or is an earlier reference. A deliberately loose upper bound on the full output bitlength is:

    2^40 (m+1)^4.

Consequently the numerical word code is less than 2^(2^40(m+1)^4+1). Replacing m by the input numerical proof code p gives one fixed-height elementary numerical bound.

These claims do not require truth of any input formula. EFA verifies the bounded syntax recursion and finite templates by bounded induction. All formulas and output buffers are below the displayed fixed-height bound. The step invariant says the translated row is a correct E_at row and its conclusion agrees literally with the input row. The only non-copy steps are the four explicit stability cases just proved. Thus the internal claim is a syntactic proof transformation, not a reflection principle. The printed fixture is evidence for the exact rule binding; the generic template argument supplies the all-formula statement.

## 4. Literal evidence

`stability.py` is the generator. `ordinary_base.py` is a byte-preserved copy of the previously frozen equality-template utility; it supplies only syntax and elementary proof-building routines. The new printer does not invoke its equality proof families.

`check_stability.py` is a separately implemented bit parser and local rule checker. It imports no printer modules. It reads the literal list/constructor/gamma code, checks every formula and argument, checks atomic-only DNE, checks MP and GEN predecessors, and performs the exact partial substitution and export freshness checks. It also compares the parsed data against the separately written JSON proof.

The 16 generated fixtures include arbitrary power terms, a large variable label, alternations of implication and universal quantification, and repeated binder labels. Their exact line and bit counts are in stability-receipt.json. The stored representative has 1,495 rows and 2,720,285 code bits, with exactly one atomic DNE row. Its bitstring SHA256 is 1bea298e982ac940162a1bed52a07481dee9d3fc5442cf54370386913a5327fb. The text file adds one final LF, so its physical file hash is different.

The independent checker rejects seven controls: non-atomic DNE, altered final formula, forward MP reference, truncation, trailing input, an invalid export freshness condition, and a capturing instantiation. Both implementations are by the author of this note; 'independent' here means separate code paths, not a second human or agent review.

Reproduction from an unfrozen copy:

    python stability.py
    python check_stability.py

The generator overwrites its own fixtures and receipts. Copy the packet before reproduction once it is frozen.

## 5. What remains

Atomic DNE can be represented by a finite Boolean identity once atoms have been translated to the raw calculus's proved Boolean tests. This note does not claim that all quantified formulas are Boolean tests. Unbounded implication cuts and universal reasoning remain in E_at, so J does not itself map proofs into raw C.

For a functional interpretation, the useful consequence is that no special realizer for arbitrary classical DNE need be inserted: only atomic stability and the explicit compositional proofs above occur. The remaining tasks are the bounded-induction/arithmetical axiom translation, local cut-preserving higher-type proof interpretation, and an elementary refutation-specific lowering from that higher-type proof to exact C. General typed normalization is not assumed elementary. A short description of a huge bound is not a substitute for a C proof of the required lowering.
