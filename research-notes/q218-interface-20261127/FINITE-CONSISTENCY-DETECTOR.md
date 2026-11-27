# Finite consistency certificates, proof generators and a fixed clock

This is an additive note to ANY-STATE-UNARY-DETECTOR.md. No fixed state bound is imposed. All occurrences of Ref refer to the ordinary Q proof predicate with unrestricted quantified formulas and shared proof lines. A string of length n is funded by a parameter of that length whenever the claim is made inside B.

## A conditional construction from finite consistency certificates

Let V(n,c) be a fixed deterministic polynomial-time certificate checker. Require B to prove that an accepted c certifies absence of every ordinary Q refutation of length at most n. The theorem is uniform in the certificate and an available length capacity. Let F be one clocked polynomial-time unary program producing candidate c. Suppose

    B + Con_G(Q) proves  ∀x V(|x|,F(1^{|x|})).

Then the unary program which accepts exactly when V rejects F’s candidate satisfies both detector obligations. A supplied refutation p forces rejection at n=|p| by V’s B-provable local soundness. Deduction of the displayed theorem in B gives Con_G(Q)→∀x V(...). Thus any rejecting certificate implies ∃p Ref(p) in B. The first implication uses no consistency assumption, and the second gives an existential conclusion. Run the detector over successive unary stages on the ordinary binary blank machine constructed in ANY-STATE-UNARY-DETECTOR.md. It has the desired full-history theorem if these certificate hypotheses are established.

An example of a locally sound checker is an ordinary propositional derivation checker for the tautology expressing that the bounded ordinary verifier accepts no proof of length at most n. Compile the fixed proof checker to a polynomial-size Boolean circuit, using a length field to encode shorter proofs. A purported proof of the negated accepting circuit has polynomial space for its explicit statements if F produces it in polynomial time. B checks its local rules against any supplied assignment by bounded induction, including the gate-definition clauses for an extension-variable presentation if that presentation is used. The conjectural ingredient in this route is an actual F and a B+Con_G(Q) proof of its certificate validity. Standard truth of each bounded instance does not furnish such a generator.

## What follows from an existing calibrated machine

Suppose a candidate M already has B's full calibration proof and does not halt in the standard model. Fix a polynomial cap P(n+2) and the B derivation which turns any ordinary refutation of length at most n into an accepting prefix of at most P(n+2) physical steps. One fixed finite subtheory S of B contains that derivation, the deterministic prefix comparison and the elementary arithmetic lemmas needed below.

Externally, on unary n, compute the actual nonhalting prefix through P(n+2) steps. Print its polynomial-length explicit history and a standard arithmetic proof that it begins blank, satisfies all local transition equations and has no halting state. Ground binary strings can be built by doubling and adding a bit. Each fixed local bit operation and step check uses the fixed elementary arithmetic proof bank. For a bounded assertion over the rows of a displayed history, join the local checks by an explicit sequence of bounded-prefix proof steps, one per row. These loops may repeat parts of the displayed history and still have polynomial output length and running time. They require no truth predicate for arbitrary Q formulas. Instantiate the fixed S comparison with this concrete prefix and conclude Con_G(Q) restricted to proofs of length at most n. Endpoint n can be supplied as a binary numeral together with its funded unary code.

Consequently an already calibrated M would give an external polynomial-time generator of ordinary finite-consistency proofs in some fixed finite S⊂B. This is a necessary consequence, not the proposed solution. Reading those S-proofs back as V-certificates would require B to prove the relevant local reflection for S, or an independent B-sound bounded format for these particular outputs. Checking syntactic proof validity alone cannot replace reflection. A B proof of Con_G(Q)↔Con(S) likewise gives no general inference from an S-proof of a sentence to that sentence.

## Fixed inputs and Rosser comparisons

A terminating theoremhood test run only on one fixed finite axiom list, with a fixed standard runtime, cannot itself carry this calibration. In the standard consistent case its rejecting run is a concrete finite fact already provable in B. A B theorem that any ordinary Q refutation forces that same computation to accept would therefore prove Con_G(Q). Under the accepted ordinary consistency comparison and second incompleteness, B does not prove that sentence. A proof-length parameter whose nonstandard initial segments matter is essential.

A Rosser-style least-proof comparison may identify a first certificate or choose between two competing outcomes. An explicit deterministic computation which tests all ordinary proof codes up to an alleged length-n witness still costs exponentially many steps in n. A bounded-length arithmetical definition of the least witness is not an instruction that an ordinary deterministic blank machine can execute in polynomial time. A new self-referential choice could satisfy the unary obligations, but would need its own B proof of the funded literal accepting prefix from p and of the ordinary existential implication in the opposite direction.

No unconditional certificate generator or machine has been verified here. The distinction between ordinary arithmetic proofs of the finite consistency instances and B-provably locally sound certificates prevents the supplied-proof normal forms from resolving the blank input question on their own.
