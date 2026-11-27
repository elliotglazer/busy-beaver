# Fixed term templates in the finite-fragment route

27 November 2026. Additive paper construction. The finite interpretation/model banks are not numerically instantiated. This note describes a supplied-proof normal form and a polynomial unary term stock; it does not give coverage of arbitrary quantified formula bodies or a blank-machine state count.

## First stage: the fixed fragment T

Take the native-to-B decoder from DIRECT-B-REVERSE-REPAIR.md, with all fixed model-bank axioms universally closed before selecting the finite fragment T. Let T contain those finitely many B axioms and the fixed Q axioms. All later renamings and instantiations are logical proof steps, not new induction-axiom instances.

Every emitted arithmetic term has one of finitely many shapes:
- subterms of the fixed CADJ, alias and equality proof bank;
- subterms of the fixed rho formula and the fixed logical templates;
- variables and fixed constants.

The raw numeric native labels become variable indices. They are not inserted as arithmetic numerals in the output object-level proofs. The correctness proof of the compiler may discuss the code X; its object-level output bank does not thereby acquire numeral-X terms.

Outside the fixed bank, quantifier instantiations in the decoder use variables. Equality congruence scans the fixed rho expression; implication and universal congruence may scan an arbitrary formula but do not create a new arithmetic function context around its existing terms. Thus variable renaming in a fixed finite template family covers all output terms.

This gives a polynomial supplied-proof Q-to-T normal form by composition with the accepted ordinary-Q-to-flatFour compiler. It does not follow merely from the existence of a short T refutation.

## Return through one fixed interpretation

For this paragraph choose a fixed ordinary interpretation I of T in Q, with fixed proofs of:
- parameter admissibility/domain existence;
- equality equivalence and congruence;
- closure/totality and uniqueness of the interpreted function graphs;
- all finitely many interpreted, universally closed T axioms.

The interpretation dimension and all graph formulas are fixed. They may contribute large constants. Their existence follows by restricting ordinary interpretability of I-Delta0+Omega1 in Q to T and paying its finite definitional extensions. Ferreira and Ferreira state the relevant interpretability theorem as Theorem3:

https://webpages.ciencias.ulisboa.pt/~fjferreira/RobinsonQ.pdf#page=16

Only a fixed finite list is used here. There is no uniform polynomial construction claimed for proofs of arbitrary full-S2 induction axioms from that theorem alone.

Use fresh coordinate variables for each source variable and fresh value variables for interpreted functions. Translate an atomic formula by introducing the finitely many value coordinates required by its source term shapes, asserting the fixed function graphs and the translated atomic relation. Source term shapes have fixed depth, so each atomic expansion has a fixed number of graph instances. Every graph argument is a variable or one of its fixed constants; do not recursively substitute a large target term into another graph template.

Translate implication/Boolean structure with one copy of each translated body, and quantify through the fixed domain formula. This yields at most a fixed multiple of the input formula's node count, before writing fresh binary variable indices.

An arbitrary translated proof is handled by ordinary shared-row proof compilation:
- fixed axiom packets are reused through prior references;
- structural and Boolean rules use fixed context templates;
- quantifier rules introduce or eliminate domain/value variables, using the fixed existence and functionality packets;
- equality substitution uses the fixed interpreted equality obligations and a structural congruence pass through the displayed formula;
- cuts/MP reference the previous roots; there is no cut elimination or proof-tree expansion.

For the quantifier substitution bridge, traverse the original displayed formula once and its fixed-depth source terms. At each atomic leaf, compare the two explicit value graphs using functionality/equality congruence. The Boolean cases combine prior closed roots; the binder case alpha-freshens local graph variables before quantification. Every witness in this bridge is a variable coordinate. Thus this pass adds no growing arithmetic term shape. Fixed coordinate arity and a bounded number of structural passes give polynomially many shared proof rows, each of polynomial printed length.

If I has parameters, retain its admissibility formula as an antecedent of the translated closed derivations and discharge it with the fixed Q proof of parameter existence. Do not substitute an arbitrary term for a parameter. A quotient equality, if present, uses the fixed equality/congruence proofs rather than treating interpreted equality as literal identity.

Under this explicit compilation discipline, the resulting ordinary Q proof again has arithmetic terms from a fixed finite template family: the interpretation/bank terms plus their subterms, with variable leaves renamed. A standard cut-preserving sequent-to-G conversion preserves this property, since it uses the terms already in quantifier inferences and fixed logical/equality templates.

This is a paper-existence normal-form argument from fixed finite data. The actual I, packet bytes and executable compiler have not been assembled. The generic selector in WITNESSED-ORDINARY-Q-REVERSE.md separately gives an FP reverse, but it alone gives no control of its output term shapes.

## Protected label compaction and a unary stock

Let N be the complete bit length of the produced ordinary proof before compaction. Let L be a fixed maximum over all numeric variable indices appearing in the chosen fixed theory-axiom list. Protect every label <=L, so the exact theory-axiom strings are unchanged.

List all other labels occurring in formulas or rule annotations, sort them, and replace the j-th distinct label by L+j. This global injection preserves equality/disequality, binding incidence, free-for conditions and GEN side conditions. Free and bound namespaces, if represented separately, receive disjoint reserved ranges. Labels in the fixed packets above L need not be protected if they occur only in logical proof derivations; protecting their finite union as well merely changes L.

The compacted proof has all labels <=L+N. Its label scans and replacements are polynomial, with bounded syntactic correctness invariants in B. Any existing raw numeric constructor guards were checked before decoding and are not constraints on these ordinary variable names.

Let S be the finite family of term templates, closed under subterms, and d its maximum number of variable positions. Generate all instances of each template by assigning labels from0,...,L+N. Their union has at most

    |S| (L+N+1)^d

members, up to harmless polynomial factors for literal encoding and duplicates. Include all equality/atomic patterns from the same finite family, or all pairs of generated terms when the only target predicate is equality. The latter gives a squared polynomial bound.

Since the whole supplied-proof composition has a fixed polynomial bit bound N<=P(n), where n is the original ordinary-Q proof bit length, this stock can be generated from unary n alone. Its definition does not inspect the unknown original refutation.

## Exact scope

This construction pays the term/atomic-pattern dimension of a supplied-proof normal form. It does not enumerate all formulas over those atoms. In particular, an arbitrarily nested universally quantified formula is a propositional atom at the paid-gate search boundary; its entire body is not covered merely because its arithmetic atomic leaves are covered.

The fixed constants in S, L and P may be enormous and are not yet calculated. The construction therefore does not establish an economical term generator, a complete polynomial blank search, or any <=218-state implementation. A direct Horn-to-G compiler may provide a much simpler explicit stock.

Status: the T-only term-template claim and protected compaction were independently checked in messages. The fixed-interpretation extension and its explicit graph/quantifier compilation are presented for file-bound independent review.
