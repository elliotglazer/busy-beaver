# A bounded investigation of unrestricted ordinary-to-raw transport

Date: 2026-11-27. Author: EFA303 lane. Status: worked obstruction to specific numerical-evaluation shortcuts, not a separation theorem for the exact 303-state machine or its raw calculus.

The previous checkpoint efa303-internal-20261127 is immutable, manifest033680e7ee07bf45efee294c544b37614473bdf16436f0e082fff17d635de6a5. Its exact resource proof is564ce42de04cca189bd65d62fbcc8b2b2f9db9ab5990d99abbcc65ae8a923014. That proof has now received conventional independent acceptance in efa303-independent-20261127/RESOURCE-REVIEW.md, SHA2565d4f60d6fedeefd860faefe2616258ff605208cdf3aac5fd7132b2d3032efd8d. None of that changes the unresolved ordinary proof transport.

## 1. A real ordinary EFA1 proof family

Let x be variable0 and y variable1. Define t_0(x)=x and t_(r+1)(x)=2^(t_r(x)), with literal binary pow and literal2=S(S(0)). Write

    B = (t_r(x)=t_r(x)),
    A = forall y ((y=t_r(x)) -> falsum).

The following ten Hilbert lines use precisely the constructors in the frozen top-level EFA1 namespace. No nonlogical arithmetic axiom or induction instance is required.

| Line | Formula | Frozen constructor |
|---:|---|---|
|0|B|reflexive(t_r(x))|
|1|B -> (A -> B)|k(B,A)|
|2|A -> B|mp(0,1)|
|3|A -> (B -> falsum)|instantiate variable1 in (y=t_r(x))->falsum at t_r(x)|
|4|(A -> (B -> falsum)) -> ((A -> B) -> (A -> falsum))|s(A,B,falsum)|
|5|(A -> B) -> (A -> falsum)|mp(3,4)|
|6|A -> falsum|mp(2,5)|
|7|forall x (A -> falsum)|generalize variable0 from6|
|8|(forall x (A -> falsum)) -> (A[0/x] -> falsum)|instantiate variable0 at zero|
|9|A[0/x] -> falsum|mp(7,8)|

The last formula is exactly exists y (y=t_r(0)), with exists defined as negated universal negation in the frozen syntax. All partial substitutions succeed: y is absent from t_r(x), and substituting zero captures no variable. The code mirrors the frozen stop-at-shadowed-binder and free-variable checks, rather than adding an alpha-conversion rule.

The executable witness_family.py constructs the proofs, verifies each used constructor, serializes the literal proof payload, parses it back with a separate decoder, and checks the decoded proof. It ran all r=0,...,64 and r=128,256,512:68 cases. It also rejected18 malformed proof or payload controls. The exact depth7 payload is included as depth7.efa-proof.bits. Its corresponding numerical code is the binary word1 followed by that saved payload.

With the flat coding in the copied PREDICATES.md, the proof code has exactly

    1413 + 840r bits.

Each additional pow level contributes20 term bits; the fixed ten-line construction prints42 copies of the varying term, giving840. The remaining framing and fixed syntax account for1413. The only changes under x:=0 are the fixed leaf-code lengths. Thus the linear count follows by induction on the printed term construction, in addition to the finite tested counts. At r=512 the actual written code has431493 bits; its conclusion has10290 bits.

## 2. What grows, and what does not

In the standard natural numbers the unique witness of the last formula is y_r, where

    y_0=0,       y_(r+1)=2^(y_r).

The first six values are0,1,2,4,16,65536. The value y_6 has65537 binary bits. Already y_7 has 2^65536+1 binary bits. The program does not evaluate the large witnesses; these values and bitlengths follow from the displayed recurrence.

There is no elementary algorithm that, from every member of this proof family, prints its numerical witness. If such an algorithm were elementary, its output value would be bounded by some one fixed-height exponential tower in the input proof code. The input code is below2^(1413+840r), while y_r has variable tower height r and eventually exceeds every such fixed-height bound. The same argument applies when size is measured by the printed proof length.

**Syntactic witness-term extraction is easy here.** The term t_r(0) already occurs in the conclusion, and copying it takes linear output size. There is no large syntactic witness term, no cut-elimination lower bound in this example, and no demonstrated lower bound for an ordinary-to-C refutation printer. The family contains true existential theorems, not refutations. A successful C printer could retain these elementary-function descriptions symbolically.

The obstruction is specifically to replacing a syntactic proof transformation by uniform numerical term evaluation, or to applying an unrestricted numerical existential-witness extraction step. A first-order proof asserting that a raw derivation exists still needs a justified special extraction step to yield the actual raw derivation; this example warns against invoking general numerical extraction there. It does not show that the special extraction required by C is impossible.

## 3. The same distinction is visible in the raw syntax

Let a_0=0 and a_(r+1)=4pair(21,a_r). This raw function description denotes r compositions of the protected unary EXP atom with zero. Under the accepted standard interpretation, F_(a_r)(0)=y_r.

The raw descriptions themselves have elementary size. With b_r=a_r+22,

    b_(r+1) <=4b_r^2,
    log2(b_r) <7*2^r,
    a_r <2^(2^(r+3)).

The first inequality follows directly from the exact Cantor polynomial; the second follows by induction from b_0=22 and log2(b_(r+1))<=2+2log2(b_r). Thus EFA can build the complete numerical syntax a_r with an elementary bound in r. It cannot obtain an elementary uniform numerical evaluator for those descriptions, because its outputs would be y_r.

This is also why the persistent-store resource result remains valid: EFA303 manipulates a_r-like codes by pairing, decoding and addition. It never replaces them by the values of the represented EXP/SUM functions.

## 4. A bounded arithmetic domain is not a replacement model

Another shortcut would interpret every quantifier in an ordinary proof inside one finite initial segment of the actual natural numbers. The logical theorem forall x exists y(y=Sx) already defeats that interpretation: at the largest x in the segment there is no such y in the same segment. The nested-power family gives the stronger numerical witness-growth issue when one tries successive finite domains.

This does not prohibit a finite proof transformation with different syntactic bounds at different places, an interpretation into a different structure, or an algebraic proof that keeps unbounded quantifiers. It rules out treating a single finite arithmetic domain as an ordinary EFA model.

## 5. The precise existing adapter that does not yet transfer

The copied HERBRAND-PRA.md has SHA2569bf78eb4a8b8ac3af984e7661aabaad8b6a48b8a73bb9b2b2c2180a61c1df680. It supplies a constructive primitive-recursive reduction of a first-order refutation from universal axioms to contradictory ground instances. Its source explicitly iterates a one-rank normalization over the maximum rank of the input proof and explicitly does not claim a uniform elementary bound.

That is sufficient at its stated PRA metatheory. Reusing it for EFA303 leaves a mathematical obligation: either provide a fixed-height bound for the particular translation actually needed, or avoid materializing those rank-by-rank outputs and prove that the chosen symbolic representation is admissible in the exact C calculus. Simply calling the old routine, or saying that each fixed rank has an elementary procedure, does not discharge the uniform EFA requirement.

Keeping a normalizer as a term may avoid printing its value. It does not by itself prove that C can turn the resulting symbolic object into a target1 derivation. That last syntactic simulation is the next required lemma, not a completed step.

## 6. Exact remaining lemma

Let E(p) be the concrete checker for an unrestricted ordinary EFA1 refutation, and C(q) the concrete checker for an actual finite current raw derivation of1. The desired forward lemma remains

    There is one elementary bound b, and EFA1 proves
    forall p (E(p) -> exists q < b(p) C(q)).                 [OC]

Both predicates and the unchanged full literal-history codec were fixed in the previous PREDICATES.md. Its Parikh argument explains why an elementary bound of this kind is necessary for the requested internal implication, rather than an optional practical optimization.

An affirmative continuation must produce a verified evaluation-free cut/proof simulation satisfying [OC], or another proof of [OC] with an explicit fixed-height bound. A negative continuation must establish a separation for these exact proof predicates. Neither the nested-power family nor the old adapter's missing bound proves such a separation.

The reverse C-to-ordinary direction is being developed separately through bounded graph definitions and actual ordinary proof templates. It must still include the raw-to-equation residual-Horn preprocessing. No claim here replaces ordinary Con(EFA1) with Herbrand, bounded-rank or cut-free consistency. The table remains exactly303 states.
