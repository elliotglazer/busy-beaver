# Arbitrary-state binary machines and unary detection of ordinary Q refutations

This note drops the state ceiling. It keeps the exact ordinary G proof predicate and the usual flat history, including all literal steps, for a deterministic binary blank-tape machine. The base is B=IΔ0+Ω1 in the conservative full bounded-induction smash presentation specified in the review folder. This note gives an exact conditional characterization and an obstruction to padding as a generic construction. It produces no unconditional machine.

## Unary decision criterion

A detector is a single clocked deterministic polynomial-time algorithm D that reads 1^n and returns one bit. Interpret its computation on 1^{|x|} using x as a capacity witness for the unary input. The two internal obligations are

    B proves ∀p [Ref_G(Q,p) → D(1^{|p|})=1].
    B proves ∀x [D(1^{|x|})=1 → ∃r Ref_G(Q,r)].

The second line is existential. D never receives p and need not compute r. Everywhere D is a fixed ordinary deterministic program with a B-verified clock, or an explicit program truncated at the clock. Using |x| avoids assuming B proves that a unary string of every numerical length n exists.

The existence of such a D with the two B proofs is equivalent, in the metatheory, to the existence of an arbitrary finite-state deterministic binary blank machine M with

    B proves ¬∃H FlatHalt_M(H) ↔ Con_G(Q).

For the forward construction from M to D, rewrite the ordinary-proof-to-halt implication as ∀p∃H [¬Ref_G(Q,p) ∨ FlatHalt_M(H)]. Its matrix is bounded. By Parikh bounding in the chosen presentation a fixed smash-language term bounds H. Hence some fixed polynomial P bounds |H| in |p|+2. Every halting duration is at most |H| under the flat coding. On unary n simulate the fixed M for P(n+2) physical steps or until it halts. Output one on halt. The bounded simulation agrees with any supplied accepting prefix by determinism and bounded prefix induction. Conversely a one output supplies a flat accepting prefix, and M's historical equivalence yields the existential ordinary proof. The polynomial-time construction of this simulation, including a polynomial-size complete literal history when needed, is funded by x.

For the reverse construction, a blank program maintains a unary stage counter n, starting at 0, runs D on 1^n, and halts on one. Otherwise it increments n. If D is clocked by C(n+2)^a, reaching the end of stage n takes at most a polynomial many source steps, including resetting work tapes. A fixed single-tape binary coding stores the finitely many simulated symbols/tracks in fixed-size blocks and performs a bounded number of tape scans per source step. The resulting physical time is still polynomial. A full trace through T steps requires only polynomially many bits in T because each affected tape interval has length at most O(T+1). The fixed compiler need not respect any finite state budget here. Block stepping, the stage counter, and the ordinary flat construction have bounded prefix proofs under the supplied capacity. If p is a refutation the first B obligation forces a success by stage |p|; an earlier success gives its actual prefix. Conversely an accepting history contains an executed positive stage and supplies enough bit capacity for its unary D input. Apply the second B obligation. This argument never appends transitions after a halt.

Thus a deterministic polynomial detector on unary proof length is enough. A program printing an actual ordinary refutation with each positive answer is a sufficient stronger condition. The earlier source-portfolio unary-finder results use explicitly stronger extraction contracts.

## Padding, self-reference and the verifier circuit

Coding a long ordinary proof and then enumerating all codes through that proof normally requires exponentially many candidates in its original bitlength. Internally replacing p by an exponentially longer padded proof p′ would first require existence of that padded object. More generally, if B proves ∀p∃Y[¬Ref(p)∨BoundedPadding(p,Y)], Parikh bounds the shortest such Y by a smash term of polynomial bitlength in |p|. Under the accepted consistency comparison, B+∃p Ref(p) has a model with a nonstandard refutation. In this model any genuine padding condition requiring |Y|≥2^{|p|} exceeds that bound. Exponential padding is therefore not a B-total conditional shortcut. Restrict the argument to genuine mandatory size bounds in the bounded matrix; an implicit exponent function unavailable in B cannot simply be inserted as a total term. Equivalent square-growth inequalities or individual fixed polynomial lower bounds suffice for the comparison.

A self-referential transition table is still a fixed deterministic table. The unary decision criterion applies unchanged. Diagonalization may affect which arithmetic theorem describes its behavior. By itself it does not supply a bounded accepting trace or prove the two detector obligations. This argument does not exclude a new self-referential construction which actually establishes them.

There is a direct sufficient hypothesis. Suppose B verifies one clocked polynomial SAT decision algorithm on all Boolean circuits, including both directions of correctness. On 1^n construct the standard bounded computation circuit for the fixed ordinary Q verifier on an unknown n-bit proof string. The construction retains unrestricted quantified formulas and shared premise references. It wires a fixed padded verifier-time computation, so circuit size and generation time are polynomial in n. Its accepting assignments give actual ordinary proof strings, and a supplied ordinary proof yields an accepting assignment at its own length. Circuit correctness has a bounded prefix proof. The hypothesized SAT decider gives D and the two required B theorems. This is a conditional implication. Mere external equality of complexity classes does not give the correctness proof about a chosen algorithm in B.

The deterministic numeric enumerator with the reviewed dense coding remains excluded under the specific earlier argument. No argument here excludes every binary machine. An unconditional B-provable unary detector is the unresolved obligation, even when the number of working states can be arbitrarily large.
