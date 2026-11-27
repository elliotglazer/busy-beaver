# File-bound review of finite certificates and conditional generators

Date: 2026-11-27. Independent additive review. No frozen source was edited.

## Exact inputs

- ../q218-baseline-20261127/PRIMARY-LITERATURE-AND-FINITE-CERTIFICATES.md — SHA256 7f44caa3bb451dd3d35d35c8ef56bdf40ad24650aeee587a050d56566103c2a2.
- ../q218-interface-20261127/STRONG-SYSTEM-CONSEQUENCE.md — SHA256 622901712c68f6cf4a94fd009e5c86226f6f51d72c26330a9d631c1d055cd483.
- ../q218-interface-20261127/CONDITIONAL-GENERATOR-TESTS.md — SHA256 15c4726f834cb9aea6c07c8db454c7797f7772a6cbc5b6605b125729b6a7cbc4.

All three were read and independently hashed from their absolute source paths in this pass. The ordinary Q/B proof predicates, B = IΔ0+Ω1 in its conservative full bounded-induction presentation, and complete literal blank-machine histories remain unchanged. This is a paper review, not an execution receipt for the optional finite-pattern printer.

## Finite arithmetic proof codes are not truth certificates

The finite-generator argument in PRIMARY-LITERATURE §2 is accepted. If B already proves that a total polynomial unary generator returns a T proof of finiteCon_T(n), a machine which halts on failure of that syntactic check is B-provably nonhalting. To refute a supplied accepting history, only its actual stage, output and correctness are needed; uniform existence of arbitrarily long prefixes is not needed.

If B additionally certified a total conversion of these packets into certificates that B knows imply finiteCon_T(n), then B would prove finiteCon_T(|p|) for each alleged T refutation p, and hence Con(T). For the specified finite presentation of S1_2 the established ordinary comparisons yield Con(T) iff Con(Q) iff Con(B) inside B. Under external Cons(B), ordinary second incompleteness excludes that unconditional conversion. A generator whose successful certificate verification is proved only in B+Con(Q) is not excluded by this reasoning.

PRIMARY-LITERATURE §1 correctly keeps a guessed witness in the feasible universal predicate and does not turn nondeterministic verification into deterministic blank search. Its Carbone discussion does not apply a theorem about Sigma1 conclusions to the Boolean-Sigma1 calibration implication without a bridge.

The §3 self-reference discussion is accepted as a statement about what its proposed argument establishes: the implication from a Q proof of the machine's nonhalting to Q inconsistency is not supplied merely by the intended external behavior. Even the proposed full-history reverse needs a B-internal Q proof-of-history construction. General external Sigma1 completeness of Q does not pay this uniform assertion. A separate additive note, SELF-REFERENCE-LOB-BOUNDARY.md, sharpens the scope by using an assumed calibration itself and ordinary B provability; it does not retroactively attribute that additional argument to the reviewed source.

## Conditional strong-system consequence

STRONG-SYSTEM-CONSEQUENCE is accepted as a conditional paper result using the pinned fixed-rank certificate interface and ordinary proof comparisons. Its use of Parikh requires only an existential short Q refutation from a supplied B refutation. It does not assume a polynomial Q-witness printer. The concrete false tautology assertion is proved in B by feasible Boolean evaluation, not by invoking unrestricted Q completeness.

The auxiliary proof relation E has B-provable local propositional reflection without adding Con(Q): a falsifying valuation would yield a short Q refutation, contradicted by the supplied fixed-rank certificate. A finite B proof of this reflection lies at a finite bounded-arithmetic level; the cited Krajíček–Pudlák simulation then applies. Con(Q) is used only to supply the generated certificate and thus to justify the composed simulator. The final level j may exceed the original level i.

The full quantified G consequence has an explicit primary-source chain in Pudlák's example following Corollary 4.11: Strong(S1_2) simulates implicit EF, which simulates full G. This is stronger than merely collecting separate simulations of each fixed G_k, and it does not rely on identifying those two assertions. The endpoints in the claimed consequence remain ordinary quantifier-free propositional formulas.

The theorem is not a proved general machine impossibility: that conclusion uses the stated conjectural strictness of strong versus weak proof systems. Nor does it provide S1_2-provable correctness of the final Strong(B)-to-G_j simulator. Its correctness has the Con(Q) hypothesis. The detector's standard language is empty, so no ordinary language-hardness or P-versus-NP conclusion follows merely from the detector formulation.

## Two conditional-generator tests

The shorter-certificate obstruction is accepted. In a model of B with an ordinary Q refutation, bounded minimization below one supplied refutation provides a least refutation bitlength N. A B theorem that consistency at every strictly shorter length supplies a locally sound certificate covering N contradicts that refutation. This is not an obstruction to a Con(Q)-conditional generator whose failure can correspond to a refutation of length polynomially larger than N.

The explicit-world lower bound is accepted at paper level. For each m-bit pattern there is a polynomial-size ordinary Q proof of a quantified conjunction prescribing m variables to 0 or S0. Globally valid incompatibility theorems prevent different patterns from sharing one endpoint world. A frame validating all those short theorems therefore needs at least 2^m worlds. It does not follow that symbolic frames, fixed-rank proofs, or a frame covering only one supplied proof have that size. The source's reported 62-pattern test was not independently rerun in this review.

## Status

These reviews do not establish any qualifying machine. The remaining constructive target is a conditionally correct root-certificate generator, with unconditionally B-provable local certificate soundness and only Con(Q)-conditional successful generation. A total syntax generator and an unconditional syntax-to-truth converter would not suffice and, in the stated case, cannot both be B-certified.