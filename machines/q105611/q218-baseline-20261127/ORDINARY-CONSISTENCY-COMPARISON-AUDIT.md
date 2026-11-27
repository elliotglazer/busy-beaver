# Adversarial audit of the ordinary Q/B consistency comparison

Date: 2026-11-27. This is an additive audit. It preserves the old files and their original evidence levels.

## Outcome

The published internal comparison really concerns ordinary consistency of Q and full S2. It is not a theorem merely about a fixed bounded-arithmetic level, a finite axiom fragment, bounded-formula proofs, or cut-free proofs. The conventional comparison with B = I-Delta-0+Omega-1 passes this audit at the paper level.

There was an exact-code documentation gap. The archived ordinary-q-flat-verifier.py specifies a list of natural-number fields. It does not specify a single-integer packing of that list. Neither the parent nor the source agent could identify a previously pinned packing. This audit supplies an explicit new binding G_gamma below. It must not be described as an old mechanically checked arithmetization.

A second evidence limit remains: the general cut-preserving sequent-to-G converter is a paper algorithm supported by local templates. There is no standalone emitted general converter, complete numeric template bank, or machine-checked B correctness proof. The paper comparison is sound with the stated conventional syntax interfaces; an exact executable theorem package remains unmaterialized.

## Published theorem and the full theory

Buss, First-Order Proof Theory of Arithmetic, section 4.3.1, printed p.139, explicitly states that S1_2 and I-Delta-0+Omega-1 prove Con(Q) implies Con(S2). The surrounding section 4.2 separately defines restricted consistency predicates, so this occurrence of Con is ordinary consistency.

Section 1.3.3 defines S2 as the union of all S2^i and T2 as the union of all T2^i. Section 1.3.5 proves S2=T2. Thus the theorem uses the full bounded-induction theory in its finite smash-language, not only S1_2.

Section 2.1.1 uses explicit finite-alphabet strings, binary variable indices and sequences of sequents whose premises occur earlier. The ordinary proof predicates are Delta-b-1 for the stated polynomial syntactic rule recognition. Logical formulas and cut formulas are unrestricted.

Primary text inspected directly:
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf
Relevant printed pages: 82, 98-105, 114-118, 139.

## Q axiom and rule check against the actual file

The archived checker has exactly the term grammar 0, variable, successor, addition, multiplication and the formula grammar False, equality, implication, universal quantification. Its seven arithmetic axioms have the same orientations as the seven displayed Q axioms in Buss section 1.1. In particular multiplication recurses in the second argument and adds the first argument on the right. The predecessor axiom is universally closed and has its ordinary existential definition. Buss's Q itself has no order symbol. Q with a defined order is a separately noted conservative extension, not silently added here.

The checker separately supplies six universally closed equality axioms: reflexivity, symmetry, transitivity, and congruence for successor/addition/multiplication. It supplies K, S, Peirce, explosion, capture-checked universal instantiation, universal distribution, vacuous quantification, modus ponens and generalization.

These rules form an ordinary classical first-order equality calculus. The use of implication and False as the Boolean basis does not restrict the formulas. MP references two earlier rows and GEN references one earlier row. Formula syntax remains an explicit tree; only proof lines are shared. No bounded-rank or formula-depth cap belongs to the mathematical predicate.

The Python implementation's fields, field_bits, depth and work limits are operational limits. ResourceLimit is not logical rejection. An uncapped mathematical verifier must also avoid Python's host recursion limit, for example by using explicit bounded work stacks. The implementation alone is not an executable total decision procedure for all mathematical inputs.

## New explicit single-integer binding

For a positive integer v, let gamma(v) be its usual prefix code: |v|-1 zero bits followed by the |v| bits of v. For a field list a_0,...,a_(m-1), define E by the binary word

    1 || gamma(m+1) || gamma(a_0+1) || ... || gamma(a_(m-1)+1).

The first 1 is a length marker. The rest must parse as exactly the indicated number of fields, with no trailing bits. Zero is not a valid encoding. The empty list has code 3, although it is not a valid G proof. Examples are E([0])=21, E([1])=82, and E([0,1])=186.

The exact word length is

    L = 2|m+1| + sum_(i<m) (2|a_i+1|-1).

This is linear in the total bitlength of the field payloads and their number, up to the header. The literal formula and proof-reference fields are unchanged.

Define Ref_(G_gamma)(p) as successful decoding of E followed by the uncapped archived field grammar/checker, with the last formula equal to False. This is the explicit numerical predicate fixed by this addendum. Older occurrences of a numerical Ref_G require this or another explicitly compared ordinary flat packing; the old Python list object alone was not such a number.

### Parsing and arithmetic bounds

The decoder scans bits from the leading marker. A gamma field begins with k-1 zeros and then has exactly k payload bits, the first of which is 1. This gives unique decoding. It checks that m is at most the number of remaining input bits BEFORE iterating over fields. Each field consumes at least one bit. It then checks exact consumption.

The G verifier likewise checks each row/block/formula length against the remaining field count before using it as a loop bound. These conditions already appear in the archived Reader/block and row-count checks. Variable-label values may be large, but are used as binary labels, not as numerical loop lengths. All comparisons and substitutions act on their bitstrings.

All input positions are bounded by L=|p|. Bit extraction only needs powers whose exponents are at most L, so their values are bounded by 2p. Explicit parsing stacks, earlier-root maps, free-variable scans and literal formula comparisons have polynomially many bits. Replacing host recursion by a work stack yields a polynomial-time total Boolean verifier; the existing capped Python program is not being asserted to implement that replacement.

The bounded prefix invariant records the cursor, exactly parsed gamma fields, row boundaries, earlier roots, and the truth of each local syntactic test already performed. Gamma uniqueness follows from its first 1 and fixed payload width. Induction on the cursor establishes encode/decode inversion and exact list preservation. For proof checking, induction on the row index checks literal local rule validity, not semantic formula truth. A fixed Omega1/smash capacity bounds the work records.

This gives a Delta-b-1 predicate in S1_2's usual finite language, with a bounded representative in the conservative B# language. It does not claim that every such polynomial-time computation has a graph bounded by a polynomial numerical term in the original smash-free language. The earlier Parikh arguments are carried out in B#, precisely to retain the needed bounded formulas.

### Comparison with ordinary explicit proof words

A finite-alphabet ordinary proof word supplies literal terms/formulas with binary labels. Convert its grammar tags and labels to fields; append literal row/annotation counts and earlier references. Each count/reference has logarithmic size in the explicit word length. Conversely print each decoded field according to its syntactic role. No term value is evaluated and no proof tree is unfolded.

For N input bits, both directions have output at most C(N+1)^2 bits under these ordinary conventions. A linear or N log N estimate often suffices, but the quadratic bound avoids depending on delimiter choices. Invalid words return a dummy code. A shared sequent proof with implicit earlier premises can find them by a polynomial scan of earlier pairs.

Therefore E does not hide a recursive Cantor-list expansion or convert an exponentially long proof into a short code. It preserves the bitlength notion needed by the existing arguments.

## The sequent-to-G proof comparison

The direct-reverse note contains a general paper conversion, using the local methods explained in DAG-QUANTIFIER.md. The latter is not itself a general implemented converter.

Map Gamma => Delta to C(Gamma) implies D(Delta), using ordered conjunction/disjunction, empty conjunction Top and empty disjunction False. Each Boolean abbreviation uses each argument once. Keep one G proof root for each earlier sequent.

Structural and Boolean rules are handled by context projection, injection and reconstruction, with fixed propositional templates. A cut uses the two earlier roots and a fixed composition pattern. It does not eliminate the cut or duplicate either earlier derivation.

For universal-right, turn the premise into P implies A(y), where P consists of the antecedent context and the negation of the other succedent formulas. The source eigenvariable condition makes y absent from P. GEN, QK and V then yield P implies forall y A(y). A paid alpha-conversion gives the literal target binder if different. Universal-left uses the literal free-for UI instance. Existential rules follow through the explicit definition and the same fresh-variable conditions.

Term/equality transport recurses on the displayed syntax. At a function symbol, instantiate the corresponding equality congruence axiom. At implication combine child directions with a fixed Boolean theorem. At a quantifier first choose a binder fresh from both terms and all exposed labels, then use GEN/QK/V. The universally closed six equality axioms are instantiated only after their binders are fresh enough. This avoids illicit capture by their fixed labels 0,1,2,3.

Every earlier helper theorem is referenced by row number. At most polynomially many displayed syntax nodes and context positions are processed. The output formulas and all binary labels have polynomial size. The local syntactic row checks supply the successor step of a bounded prefix invariant in B. The finite fixed propositional/quantifier templates can be fixed as standard proof objects, although their complete numerical bank has not been emitted here.

At the endpoint, a source proof of not(0=0) yields False using the equality-reflexivity theorem; an empty sequent yields False using Top. Conversely G's False entails either source contradiction convention by a fixed logical derivation. The reverse G-to-sequent conversion uses fixed axiom derivations, cut for MP and universal-right for GEN.

Thus the paper algorithms give B-correct polynomial supplied-proof transports between ordinary source Q refutations and G_gamma refutations. This audit finds no semantic, eigenvariable, cut, sharing or equality mismatch in that construction. Its unimplemented status is a limitation of verification evidence, not a proved obstruction to the transport.

## Full B, conservative expansion, and which directions are needed

B-PRESENTATION.md selects the full finite-language expansion B# with length, halving and smash graphs and all bounded induction. Its per-formula common-bound construction supports the conventional conservative expansion. For an induction endpoint N, take a sufficiently large finite Omega1-bound chain for the terms in that fixed formula, and use its final bound as a parameter in the translated bounded induction. There is no use of total unrestricted exponentiation.

At the union level, PIND and IND have uniform schematic conversions. IND proves PIND by bounded strong induction. For the other direction, the source divide-and-conquer proof uses a bounded formula with constant-many occurrences of the given formula; its required level may increase. It does not require a fixed level i for all incoming formulas.

Importantly, the no-go arguments do NOT require an unmentioned uniform translator from arbitrary full-S2 proofs back to raw B proofs. Let T be the conventional full-S2 presentation of B#. A hypothetical raw-B calibration lifts into T. T then uses the published internal Con(Q) implies Con(T), the G_gamma transport, and ordinary second incompleteness for T itself.

For the statement about raw B's own ordinary consistency, the required uniform direction is raw-B proof -> T proof. Base-language bounded induction is already available in full T2. The single chosen Omega1 axiom has a fixed T proof. The source sequent/Hilbert conversion retains cuts and sharing. Compose this inclusion with the published comparison, then transfer the resulting fixed original-language theorem through conservativity. Q proof -> raw-B proof is the ordinary inclusion.

This establishes, conventionally,

    B proves Con_(G_gamma)(Q) iff Con_ordinary(B).

The exact original Omega1 graph and an executable raw-B proof checker are not numerically printed in B-PRESENTATION.md. Thus this audit does not claim an already materialized exact raw-B predicate package. The argument permits the standard ordinary presentation specified there, while the strengthened statement with a fully serialized raw-B verifier still needs that implementation-level binding.

## Existential versus proof-producing versions

The source theorem first gives

    S1_2 proves Ref_source(S2,r) -> exists q Ref_source(Q,q).

Its proof predicates are Delta-b-1. Add a dummy branch for invalid r, apply Parikh, then level-1 witnessing. This yields a fixed FP selector in the source formats whose correctness is provable in S1_2. The particular selector program has not been extracted.

Compose that selector with the B-correct polynomial G_gamma transport and the raw-B-to-T inclusion, when that raw-B format is fixed. This gives a B-correct polynomial supplied-proof printer at the conventional existence level. It does not follow by applying FP witnessing to an arbitrary theorem of full B.

For the existing native decoder, its output was deliberately chosen in the full-S2 format, so the input-side format conversion is only recoding. No arbitrary S2-to-raw-B proof elimination is needed.

None of these statements produces a polynomial-time blank search for a Q refutation. They take an already supplied proof as input. They do not prove that every machine run prefix has a full literal code.

## Pins and finite checks

- Archived ordinary-q-flat-verifier.py: 25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284.
- B-PRESENTATION.md: 531fa11897e6b8a61bce8f93c037435ab77b7b8ae3dc9ee0686de33db63a3372.
- DIRECT-B-REVERSE-REPAIR.md: ca5fa3c920ab9bf28fb990d2c8cfc1f0a53a7155805d0e94366a3c8075d97b1c.
- DAG-QUANTIFIER.md: 780265ee017dc38190d4bbf159ecb5004b442c245e80ea71f8a66ed7c844f31f.
- WITNESSED-ORDINARY-Q-REVERSE.md: 73c4b9eaea69b8371ad1f474b7877743faa162c5fe5175290d9a7de1b2709a0d.
- New ordinary_q_gamma_codec.py: 8b91cb3fdc267bf2e39c1adf0d36a5cc0fd750c5ee17a52e7823a839857fd738.
- New check_ordinary_q_gamma_codec.py: 06c55c2630ce289cf0e2fae1e3a0e0a81360a28f75c06e99a45eb999772cc57c.
- New ordinary-q-gamma-codec-checks.json: 9fb219f4079d8b8bc7720d9ded605d64b138d6cc9c185395b3fcdb72a1460f5e.

The new checks passed 781 field-vector roundtrips, canonical decoding checks for all 65535 positive integers below 65536, and 18 roundtrips preserving accepted proof prefixes under the archived G checker. These are finite packing checks, not an internal B theorem or verification of the whole sequent converter. The new binding preserves the ordinary proof content while making the numerical code explicit.
