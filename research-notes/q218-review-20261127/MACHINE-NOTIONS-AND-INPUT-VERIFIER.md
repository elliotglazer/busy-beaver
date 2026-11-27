# What B can verify for the three machine notions

Date: 2026-11-27. Additive result. Ordinary Q consistency is unchanged.

## Positive theorem with supplied input

Fix Ref_Ggamma(p) as the ordinary Q refutation predicate pinned in GAMMA-COMPARISON-PEER-REVIEW.md. There is an effective fixed deterministic binary input machine V whose accepting computations satisfy, already in S1_2 and hence in B,

    Ref_Ggamma(p) <-> exists H AcceptHistory_V(p,H).

For an input of N bits, V runs in a fixed polynomial in N and its complete accepting history has polynomially many bits. This is not a claim that it finds p from no input.

The new executable ordinary_q_input_verifier.py, SHA256 618ba424f7ab959cbf88ebe0f0c429d87d1103521df4f2205d73f0145c80f361, gives the exact high-level verifier. Its two entry points are verify_code(p, require_refutation=True) and verify_fields(xs, require_refutation=True). It uses arithmetic G_gamma decoding, explicit parse stacks, a canonical node arena, and the exact original eleven rules and thirteen fixed axiom heads.

It has no logical depth cap, host recursion, truth oracle, or axiom admitting an arbitrary conclusion. Each arena root is either a subtree of a supplied explicit term/formula or one member of the fixed constant axiom bank. Structural sharing therefore cannot conceal a larger unfolding than the explicit input already paid for. All label operations compare/copy binary names. Numerical labels never control a loop. Repeated free-variable and substitution checks are polynomial because their traversals are bounded by these explicit source trees. Linear arena interning avoids depending on a hash-table worst-case assumption.

The finite implementation checks passed 69 valid ordinary proof prefixes, 1500 mutated streams compared with the archived checker, 69 G_gamma roundtrips, and a valid 50758-field proof with 1100 nested quantifiers. Since Q is consistent, these positive tests are prefixes, not refutations. The Boolean verifier is implemented; a complete binary transition table and formal B proof of its compiler have not been emitted by these tests.

The mathematical existence and arithmetization use ordinary finite-program compilation with polynomial overhead. A binary input can be self-delimited by fixed-size bit blocks. Work arrays, elementary binary arithmetic and the explicit stacks compile to a finite-track tape program, then to one binary tape. The required literal histories are still polynomial in supplied input length. Fixed iterates of Omega1/smash fund them; unrestricted exponentiation is unnecessary. The exact polynomial degree depends on the selected low-level compiler and is not inferred from the Python timing.

Buss, section 1.3.4.1, printed p.104, proves the arithmetization of polynomial-time functions/predicates in S1_2 and explicitly notes the equivalent direct TM-computation treatment. Section 2.1.1, printed pp.114-115, applies this to ordinary proof syntax. [Primary text](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=26).

## Existential input and nondeterministic blank execution

It follows in B that

    not Con(Q) <-> exists p,H AcceptHistory_V(p,H).

If the statement must use halting rather than acceptance, replace rejecting exits by a permanent nonhalting loop. Call that partial deterministic input machine V+. Then the same equivalence uses HaltingHistory_V+ on input p. A total verifier's mere halting is not a refutation test: it also halts on malformed inputs.

There is also a fixed blank nondeterministic binary machine N that chooses a finite self-delimited binary word p, then runs V+. Each successful branch has a full literal history of polynomial size in |p|, and every halting branch supplies the accepted word. Hence

    B proves not Con(Q) <-> exists a complete halting branch of N.

The guessing stage need not stop on every branch. This is an unbounded blank nondeterministic machine; it is not being described as polynomial-time in the zero-length blank input. Its particular successful branch is polynomial in its guessed witness length. Equivalently, the length-indexed verifier on unary n guesses at most n bits in polynomial time.

## What does not follow

Ordinary Busy Beaver uses a deterministic fixed blank machine. Supplying an existential input or choosing one nondeterministic branch does not give that machine. Deterministically trying every n-bit candidate can require exponentially many checks. The proof that a supplied p has a short accepting verification history does not fund that entire search history in B.

The difference is internal provability, not a denial that the standard machines compute the same semidecision problem. In the standard natural numbers, exhaustive deterministic search halts exactly when some proof is accepted. With full literal histories in B, the extra deterministic-search completeness theorem is a separate requirement.

These positive verifier/branch theorems answer the claim that B cannot handle Turing machines: it can, including complete polynomially bounded computations. They do not prove the original deterministic blank, full-history consistency calibration.
