# Independent review of the new ordinary-Q number coding

Date: 2026-11-27. Additive review; historical snapshots remain unchanged.

## Decision and exact scope

Accepted at the paper level: the new G_gamma code preserves the ordinary, unrestricted Q calculus in the archived field-list verifier and permits polynomial-bit syntactic translations. The gamma implementation also passes an independent arithmetic-decoder test.

This fixes a real documentation gap. The old verifier accepted a Python list of fields, not a pinned single natural-number proof code. G_gamma is the new explicit binding. It must not be described as an implementation or numerical predicate that had already been verified in the old snapshot.

The general sequent/Hilbert transport remains a paper construction. A complete executable converter, serialized finite template bank, and exact raw-B verifier/choice of Omega1 graph have not been supplied by this addendum. Those evidence limits survive this review.

## Sources inspected

- q218-baseline-20261127/ORDINARY-CONSISTENCY-COMPARISON-AUDIT.md, SHA256 dfdbf185b1d5d2ad7f2b750fbc641b705ce03733aa763071fb8bab1718698e9f.
- q218-baseline-20261127/ordinary_q_gamma_codec.py, SHA256 8b91cb3fdc267bf2e39c1adf0d36a5cc0fd750c5ee17a52e7823a839857fd738.
- Archived ordinary-q-flat-verifier.py, SHA256 25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284.
- The frozen B-PRESENTATION and DIRECT-B-REVERSE-REPAIR sources cited by the audit.

Buss's primary chapter, section 4.3.1, printed p.139, explicitly gives the internal implication Con(Q) -> Con(S2) in S1_2 and in I-Delta0+Omega1. This is ordinary consistency, distinct from the restricted predicates of the surrounding discussion. Here S2 is the full union, not just S1_2. [Primary text](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=61).

## Exact number and size bounds

For fields a_0,...,a_(m-1), the binary code is

    1 || gamma(m+1) || gamma(a_0+1) || ... || gamma(a_(m-1)+1).

Its exact bitlength is

    L = 2|m+1| + sum_i (2|a_i+1|-1).

The leading bit is a marker; the code is positive. The empty list has code 3 but is not a refutation. Every field consumes at least one bit, so m <= L. Successful parsing gives each field at most L bits and numerical value less than 2^L <= 2p. No recursive numerical pairing of the list is performed.

The decoder checks the parsed count against the unconsumed number of bits before its field loop. A huge numerical count therefore causes rejection, not a huge loop. The archived G reader likewise checks row count and block lengths against remaining fields. A large variable label is compared as binary data; it never sets a traversal bound. Formula trees are explicit in the input. Equality and substitution matching traverse these trees and their displayed annotations. No hidden formula-DAG unfolding is involved.

For a supplied p, cursor positions and binary extraction powers are bounded by L and 2p respectively. Parsing stacks, root maps and syntactic comparisons require polynomially many bits in L. Fixed iterated smash bounds fund those work records in B#. The corresponding bounded-prefix proof is about successful local syntax checks, not truth of arbitrary formulas. This justifies a bounded representative in the stated conservative language. It does not assert an unqualified polynomial numerical bound in the smaller language lacking smash.

In the other direction a supplied ordinary explicit proof word has an already available string length N. Its field encoding has at most C(N+1)^2 bits, including delimiters, labels and references. Fixed smash capacity funds the entire output and the append loop. Hence no unrestricted total exponentiation is used to print that code.

## Ordinary calculus and comparison

The actual field checker has the seven Q axioms, six closed equality axioms, K/S/Peirce/explosion, capture-checked UI, distribution, vacuous quantification, MP and theorem GEN. The end formula is False. Only derivation lines are shared; arbitrary first-order formulas and cuts are allowed.

The paper sequent translation keeps one closed root per earlier line, retains cut as composition, uses ordered context projections/reassembly, and checks the eigenvariable condition before GEN. Equality replacement needs the stated freshening of fixed equality-axiom binders. With that condition, no semantic or calculus change was found. The reverse contradiction conventions use fixed reflexivity/False templates. These are ordinary proof transports, so binding G to this encoding does not replace Con(Q) with a weaker bounded-proof consistency.

For the raw B endpoint the audit properly distinguishes two operations: lift raw-B proofs into the full conservative presentation T, then transfer the resulting fixed original-language theorem by conservativity. It does not infer a uniform efficient T-to-raw-B proof transformer. The no-go arguments can be run directly in T. The conventional ordinary consistency comparison is therefore unaffected by that unmaterialized reverse transformer. The exact raw-B numeric verifier is still an implementation-level obligation, not something proved by the gamma tests.

## Independent execution

check_gamma_independent.py uses shifts and integer masks rather than the source's string parser. It agrees on all 131071 positive codes below 2^17, on 1555 field vectors, and on adversarial malformed inputs. It also checks 32-, 256-, 4096- and 16384-bit labels and oversized count headers. Exact source pinning is enforced in the test.

The executable receipt is gamma-beta-independent-checks.json. These finite checks establish agreement on the tested cases. They do not constitute a formal B proof, a general sequent converter, or a Q-calibrated machine.
