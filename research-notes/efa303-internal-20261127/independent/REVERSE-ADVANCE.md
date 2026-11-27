# Bounded reverse-transport advance for EFA303

Date: 27 November 2026. This packet completes exact raw-Horn preprocessing and a small ordinary equality-template bank. It does not complete raw-calculus to ordinary EFA1 proof conversion.

The separately frozen RESOURCE-REVIEW.md accepts the elementary raw-refutation/full-literal-history comparison. Its result and snapshot are unchanged.

## 1. Exact raw proof extraction

raw_equation_printer.py consumes precisely the raw C predicate in source-copy/PREDICATES.md. The input is a positive binary word code, with its leading marker removed and all remaining integer fields gamma-framed. It checks complete consumption, the exact nineteen axiom instances, zero0, dummy2, bridge7324, earlier references and the literal MP equation. Production target checking requires raw1.

For each input line the extractor retains one of:

- zero;
- dummy;
- an Equation-DAG reference for an equality head;
- bridge7324;
- a residual of one actual axiom, retaining its three original raw parameters and at most three already consumed Equation references;
- raw1 together with an Equation reference proving (0,4).

These are syntactic classes, not interpretations in an arithmetic model. Equality codes have residue3 modulo4. Nonzero Horn implications have residue0 and equality antecedents. Their final head has residue3, so none is the bridge whose final head is1. Pair injectivity determines every MP decomposition. In particular a major formula0 is the real implication alias I(0,0), and can only produce0 from0.

When a residual consumes its final premise, the printer appends exactly one Equation node with the matching frozen rule. Earlier partial applications append no Equation node. Every minor consumed by a Horn residual is forced to be an equality proof. A bridge application consumes E(0,C(1,0))=59 and exposes the Equation goal (0,4). Zero and dummy cannot masquerade as those premises.

Thus an accepted raw proof of1 yields an actual nineteen-rule Equation proof of (0,4). No whole-function semantics, truth test, cut elimination, model, or consistency premise enters this step.

The module also reinserts an Equation DAG into raw AX/MP lines. A rule node uses its original axiom plus one MP per premise, at most four raw lines. Given an Equation goal (0,4), it appends the genuine bridge and final MP. Repeated Equation premises are shared by earlier references. No proof tree needs unfolding.

This is the explicit quantitative implementation of the ideas in the pinned HornErasure.lean and HornRules.lean sources. Those files are copied for source correspondence; this pass did not build Lean or treat their presence as a kernel receipt.

## 2. The Equation witness has a fixed code and bound

An auxiliary Equation-DAG word begins with gamma(number of nodes), gamma(root index). Each node prints gamma(i), gamma(a), gamma(b), gamma(c), gamma(number of premises), the earlier premise indices, then gamma(left), gamma(right). There are at most three premises. Wrap the resulting word with the same leading marker1 convention.

decode_equations checks this format and every rule using the symbolic frozen axiom ASTs. That checker is separate from the printer's manually written nineteen-rule table. The source AST pin is 379fe9cccd2cfc1211e91fae29ec1d6a53180838651b3cddbd2fabbc332052c3.

There is at most one Equation node per raw input line. An output parameter was printed in an input axiom line. An equality's two component codes are bounded by its printed equality code. Earlier-reference indices are bounded by the input line count. If n is the input code's bitlength, each such integer field has at most n bits and there are at most eleven fields per Equation node. A conservative complete output-word bound is 100(n+2)^2 bits.

All scanners range over supplied bits or earlier rows. The fixed numerical axiom expressions involve only a constant number of pairings and additions, so their arithmetic and any rejected oversized result have fixed polynomial bit bounds. Loop invariants for the classification and Equation checker are bounded. Consequently EFA verifies this preprocessing and its elementary code bound. It also verifies reinsertion by bounded induction on the Equation list.

This gives an exact, code-bound input interface for the remaining ordinary proof printer:

    raw C refutation -> Equation-DAG(0,4).

It does not give the still-missing interface from that Equation DAG to an ordinary EFA1 falsum proof.

## 3. Executable extraction evidence

check_raw_equation_printer.py checks 178 valid proof-prefix cases, all nineteen schemas, and complete firings of all five conditional Horn rules. The three-premise induction rule is fired from genuine zero-composition equations, not from assumed equality premises. Repeated zero MP is tested for a chain of1000 steps. There are4096 arbitrary field-word roundtrips and22 deliberate malformed raw/equation cases.

For each applicable positive prefix, the extracted Equation DAG passes the independent AST rule checker, its integer code roundtrips, and reinsertion passes the raw checker with the same final equality. The production target is not relaxed: these are explicit prefix-mode tests. No raw refutation or Equation(0,4) fixture is invented.

## 4. Actual ordinary-EFA equality templates

ordinary_equality_templates.py prints six families using only the exact frozen EFA1 constructors k, s, reflexive, leibniz and mp. The saved bank contains concrete ordinary derivations with free term parameters represented by ordinary variables:

| Template | Primitive rows in the saved instance |
|---|---:|
| t=u -> u=t | 17 |
| t=u -> (u=v -> t=v) | 53 |
| t=u -> S(t)=S(u) | 17 |
| a=b -> (c=d -> a+c=b+d) | 89 |
| a=b -> (c=d -> a*c=b*d) | 89 |
| a=b -> (c=d -> a^c=b^d) | 89 |

The proofs first use reflexivity and a literal Leibniz instance under one or two temporary hypotheses. A fixed K/S deduction construction then removes those hypotheses. Every saved row is a genuine primitive constructor; there is no retained ASSUME, CALL, derived equality rule, or arithmetic oracle.

Leibniz records the exact variable label, formula, both successful substitution results, and both terms, in the declared frozen order. Fresh labels are chosen outside all parameter terms. The verifier implements the actual stopping-under-shadowing and inactive-substitution cases, and rejects capture. This includes the power-congruence theorem as a logical function congruence; it asserts no monotonicity of binary power and does not mishandle0^0.

The bank includes each full proof and its ordinary integer code, using the explicit prefix-token convention in PREDICATES.md. An independently written parser reconstructs all row arguments from that code and the primitive checker verifies them again. Eighteen instances cover variables, compound terms and large variable labels:1062 primitive rows,1063 corruptions/capture cases rejected, and18 complete integer-code roundtrips. A separate shadowing case is accepted.

These are useful exact logical templates, not the entire graph-definition library. The reference generator uses ordinary recursive syntax traversals for these finite instantiations. The saved concrete bank is the executable output certified here; no claim of a completed all-input machine compiler is made from it.

## 5. Reviewed graph suppliers and a concrete simplification

The copied represented-bounded-sum-source-proof.txt supplies the bounded graph recipes and the crucial cross-radix uniqueness argument. Its Prefix induction uses one fixed radix and global bound for a requested length; the comparison of two lengths uses the stronger digit-agreement invariant with potentially different radices. This avoids comparing unequal trace formats as though their codes shared one radix.

The copied binary-power-expansion-source-proof.txt supplies ordered-arithmetic, bounded division and digit-append arguments. These are mathematical sources for ordinary proof templates, not an already emitted Hilbert library. Their unary-EA prerequisites must be bound back to the exact nine binary-power EFA1 axioms, with E(x) merely the abbreviation2^x.

A direct graph printer can avoid a generic finite-definition-elimination theorem: emit every graph, bound and proof immediately in the original EFA1 language, with no new function symbols in the output. Composition and pairing then use bounded value witnesses; SUM uses the explicit bounded trace. This is an architectural simplification, not a claim that its quantifier and graph proof templates have already been printed. If an implementation instead introduces defined symbols, it must pay a separate exact elimination printer.

## 6. Named remaining ordinary-template obligations

The next library tasks are concrete:

1. From the exact nine arithmetic axioms and exact bounded-induction constructor, print ordered-semiring identities, predecessor/order facts, cancellation, and the unary2^x identities. The equality templates above supply only their logical equality manipulations.
2. Print bounded division/remainder existence and uniqueness, Tri/Pair totality, unique bounded inverse coordinates, projection/eta laws and monotone bounds.
3. Print the Dig graph's uniqueness, append preservation and fixed-bound trace existence, with all witness bounds and fresh-variable conditions explicit.
4. Print the represented SUM totality, cross-radix agreement, zero/successor equations and monotone-majorant proofs, parameterized by the two child graph packets.
5. Print base raw-function graph packets and fixed composition/pairing graph templates. Preserve unused atoms as zero and the sole comp(0,0)=0 constructor alias without evaluating raw descriptions.
6. Bind all nineteen Equation rules to whole-function graph-equality derivations. In particular, the three-premise induction rule needs its literal bounded matrix after graph expansion, not induction on an unbounded function-equality sentence.
7. Supply the necessary capture-safe logical quantifier templates and graph-substitution proofs in the exact EFA1 Hilbert presentation. Direct original-language output avoids a separate defined-symbol elimination stage.
8. From the translated Equation(0,4), instantiate the input at0, use the zero/successor/composition graph packets, and derive falsum using the exact successor-nonzero arithmetic axiom.

Until these finite packets and their composition are present, no certified numerical constant K for the old full-printer recurrence has been obtained. The recurrence remains a bound scheme conditional on that library. Nothing here resolves unrestricted ordinary-EFA to raw conversion, invokes a Herbrand substitute, or claims a new EFA-provable ordinary-consistency calibration.

The reviewable advance in this pass is exactly: complete raw residual extraction/reinsertion with fixed codes, plus six actual checked ordinary equality-template families and this explicit remaining-library interface.
