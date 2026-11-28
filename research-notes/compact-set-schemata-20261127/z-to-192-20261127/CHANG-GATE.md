# The pointed-hull machine and the power gate

The pinned ZF192 numerical appendix uses implication I(u,v)=4 pair(u,v), membership M(u,v)=I(u,v)+1, Q_j(u)=I(u,j)+2, and E(u,v)=I(u,v)+3. The special code 0 is decoded as truth and F=1 is M(0,0). Formula variables are numerical labels. The seven logical heads are followed on the applicable AX branch by a pointed-hull gate on the same three mutable input registers. Modal names alone do not specify this encoding. The upstream model argument collects all least-rank witnesses over a set of requests, repeats the construction along omega, then uses marked bisimulation and a well-founded subdomain to recover ZF in a model satisfying those gates. Both the collection at a stage and the collected iteration use Replacement. No Choice is required for collecting *all* minimal-rank witnesses. Ordinary Z does not supply those two uniform set-existence steps. The well-founded power tower used here is indexed internally but never collected into one set.

## An emitted arithmetic gate

Let the input formula be the number p, x=1, a=2, s=p+4. The binder s is above all numerical labels occurring in the decoded p. This follows from the inverse-Cantor arithmetic: children of any positive even implication or quantified skeleton have smaller codes, and each label in an atom is bounded by its code. Code zero is handled as the decoded truth constant. In particular there is no need to recognize well-formedness or to test whether s is free. Other variables of p remain free as parameters. Reserve label zero for the numerical falsity convention.

    U = I(M(x,s),p)
    C = I(p,M(x,s))
    L = I(Q_s(I(M(s,x),M(s,a))),C)
    unary(p) = I(Q_s(I(Q_x(U),I(Q_x(L),F))),F)

The two high-level conjuncts share a single s. Negating the universal closure of U→L→F expresses existence of this common witness under the intended false interpretation of F. With t=3, add the condition Q_t(I(Q_x(M(x,t)↔M(x,s)),E(t,s))) before the innermost F to request a rigid witness. The usual classical expansion of ↔ is implemented in the circuit file. The bound t occurs only in its rigidity test. The argument for the two-generator theory is in UNIQUE-POWER.md. Fixed ordinary Infinity can be combined with that gate in a single conjunction to retain one extra AX output, or emitted on a dedicated scalar selector. Distinct selector behavior would need its own completeness proof.

The straight-line generator chang-cost.mjs produces chang-circuits.json. A Q instruction takes the body code as its first operand and the binder label second; its evaluator is precisely I(body,binder)+2. The following quantities count shared constructor operations and full tree occurrences. A dynamic p+4 is a single addition at this level, though the register machine may need multiple increments or moves. Duplicating a subexpression in a serialized postfix tree costs both occurrences.

| Formula output | Shared operations | Unfolded operations |
|---|---:|---:|
| Pinned pointed gate | 32 | 36 |
| One-bound power sandwich | 15 | 21 |
| Two-bound mask sandwich | 24 | 34 |
| Power sandwich with rigid output | 26 | 38 |
| Fixed Extensionality in ordinary named syntax | 12 | 14 |
| Fixed ordinary Infinity | 36 | 42 |
| One bundled Infinity-and-rigid-gate output | 65 | 83 |

The generator measures formula construction only. A properly shared register program has to allocate storage and transport its operands; the source back end also scans a stored unary instruction word. No literal binary state estimate follows from the table. Bundling the full seed shows that shrinking the variable gate alone does not reproduce Chang's 192 states.

## Calibration gaps for changing Chang's source

* In Halting/Prov.lean the record provRules includes both the ordinary trace closure fields and a field gate, instantiated using membership in the original pointed-axiom predicate. One cannot reuse that entire record after changing the gate. Isolate its gate-free logical operations or re-establish the exact fields needed for general first-order refutation.
* Halting/Premise.lean uses the implication from an ordinary proof in its first-order source to a numerical trace, conditional on numerical proofs of the translated axiom at **every variable offset**. Halting/GateC.lean constructs a particular proved, padded relation code gRf and proves alpha conversion to the ordinary sentence via membership modulo indiscernibility, followed by trX_toFound. Halting/GateHull.lean replaces equality atoms by indiscernibility to project a parameterized formula to the quotient. For the proposed gate the analogous lemma must allow all unbounded filters, the rigid-output equality, and the fixed Infinity sentence. Proving that the new raw numeric formula is valid in ordinary Z models only supplies the sound direction. It does not establish these translated-axiom proofs. A simple binder permutation that captures a reserved label is insufficient.
* Code 1 denotes self-membership at label 0. Z proves universal irreflexivity and proves each emitted gate (including a rigid witness). This discharges the semantic soundness obstacle for the Z-to-numerical consistency direction, using Foundation in the host Z. The abstract two-generator ambient theory may have self-membership. Its ordinary proof checker has primitive falsity; any numerical completeness proof must translate that primitive or work inside the interpreted well-founded domain. It cannot assume irreflexivity in all ambient models.
* A binary implementation must replace the actual output-emitter fragment in the AX control graph, retain the store interface under arbitrary incoming tape/frame values and prove a selecting proof word for every added seed/gate. Then the literal source simulation, coverage and accepted-history correspondence need new checks. Neither the old code hash nor its 192-state bound certifies a new emitter. The verified generic machine provides an independent reference relation for this work.

Read the source at [the archived ZF192 paper](../../../machines/zf192/zf192.tex) and ../consistency-calculus-20261119/zf/baseline/ProofSources/Halting/{Prov,Premise,GateC,GateHull}.lean. The numerical circuit and its size are reproducible; a Chang-style literal table and the all-offset logical lemma remain open.
