# PA184 follow-up applications and evidence

Working follow-up to the 2026-11-27 PA184 Protocol A manuscript 1.0. This directory retains proposed proofs, their executable finite certificates and review scope. The frozen conditional release has its own ledger. A release changing the calibration must incorporate these arguments into a complete new manuscript, bind all inputs and outputs, build its PDF, and run the final author check.

## Applications

| ID | Input, hypothesis and resolution | Consumer |
|---|---|---|
| R01 | Source is the exact PA196 3,812-leaf Program.lean at BusyBeaver 88c1fdbb. Every opcode, both decrement edges and every jump must match the identified register assembly. check-register.cjs computes a nonoverlapping partition with exactly one mark per row. | K, register-commands.tex, source grammar and assembly. |
| R02 | A register transfer saturates by its initial source count. The reader consumes the Cantor seed by successive diagonal advances. Pair formation has (X=m) and (Y+triangle(m)=b+triangle(a+b)) at its comparison boundary. A comparator consumes the common part and clears leftovers, with exact equal/unequal targets. | All unbounded microprogram loops, including input zero. Register-commands paper first two sections. |
| R03 | Decode 264 AX operations directly from the raw graph. Apply them to symbolic top/fields and an annotated stack over arbitrary bottom; compare to independently constructed six heads, rho, generalization, saved top and gate, using only 0+x=x+0=x. Two original input fields are consumed in order y,x. | AX command on every store. 83 expression nodes; two equality tests outside this plan clear disallowed gate. |
| R04 | Sequence fetch dispatch, Shift, MP and AX with a clean scratch convention. All successful paths are positive, the sum-one failure reaches PC10 and the start contract is PC25 on (N,T,W,0,D,H,0,0,L). | K and reverse halt extraction by t+1. |
| P11 | In ordinary first-order identity, adjunction and full separation, Kuratowski records have uniquely recoverable coordinates even if many distinct sets have the same members. Define finite ordinal-like domains by membership order, exact initial segments and existence of minimum/maximum in every nonempty subset. | finite-ordinal-interpretation.tex, domain and valid graphs. No extensionality axiom. |
| P12 | For each domain x, separate the set of positions at which a definable construction fails. A least failure and a greatest predecessor yield prefix induction; extending a graph needs a single new record. This proves finite collection and recursive histories without using PA induction in the set theory. | Equivalence by graph isomorphism, total and functional interpreted arithmetic. |
| P13 | Use this recursion for addition and multiplication, successor for one and positive difference for less. Check all 17 arithmetic constructors, nine equality constructors and arbitrary interpreted induction. In addEqOfLt the actual bound is z<y+1. | A direct PA interpretation in the intermediate theory. |
| P14 | A 57-row universal schematic certificate from the proposed restricted-implication proof recipe is checked independently. Each row is a dominated-rho introduction or an MP of explicitly substituted earlier schemata. Dominance follows by structural subterm order and any recorded hypothesis. Rows 13,16,57 give K, Peirce and S with no remaining guard. | native-first-order.tex, classical propositional proof compilation. |
| P15 | Gate extraction, two-sided membership rewriting under oriented primitive equality, and head-5 witnesses implement pure first-order instantiation. Compare two realizations under primitive guards in either orientation, with fresh binder pools and a direct body induction. | Uniform interpretation of logical criteria in the native grammar. |
| P16 | Ordinary identity is membership-neighborhood equivalence after compiling pure first-order logic. Full separation uses an arbitrary padded property. Adjunction uses a separate free gate point b and parameter y, specializing b=y after eliminating the witness. It avoids capture under the gate's inner U_b. | Native interpretation of the intermediate theory. |
| P17 | Parse exact Foundation syntax and HFS sequents. At a universal child, prepend a fresh value to the parent free-name environment; at a shift child, drop its first entry. Actual free/subst/qVec commutation is checked by constructor induction. The default name avoids partial environments and is removed using existence of a domain at the end. | foundation-refutation.tex, all ten source derivation tags, including arbitrary nonstandard proof length. |
| P18 | Exact InductionR carries m,b,k and the opened original body. Use m named bound slots, verify shift-fixed b has no free slots, and use the equality to indBodyVal(k) to supply an interpreted parameter induction. Close exactly m times; m=0 and redundant slots are included. Foundation ofFinite gives a finite disjunction of original axiom numerals. | Uniform Foundation ordinary-refutation to native line proof, independent of the PAeq intermediate implementation. |
| P19 | Reverse compiled proofs are emitted as actual Foundation rules. Complements are syntactic negations, and universally quantified formulas can be instantiated using exsIntro on their negatives and axL. For an induction template construct h=indBodyVal(k), abstract free indices in h to form b, choose m from its maximum occupied free slot and use the actual InductionR tests at alls(b,m). | foundation-soundness-emitter.tex and 1.0 native soundness lemma. |
| P20 | Alternative pinned verifier reconstruction: square pairing B is used by HFS vectors; triangular pairing p labels command trees. Prove vector append/length/lookup, bounded graph stages and rule rounds. Traverse preceding-round dependencies in a rectangle of at most f(b+1) cells. | P03-verifier.tex. Independent of the new direct P route, which emits line proofs without this converter. |
| W01 | Primitive-recursive execution and prefix predicates establish a proposed PRA comparison of the physical, register, scheduler and native-line witnesses. For the exact Foundation ordinary sentence the PRA proof-object predicate and representation equivalences require an additional lower-base audit. | PRA-witnesses.tex. Does not upgrade the headline ordinary comparison to PRA. |

## Reproduction

Use Node 18+ and the exact S01 upstream commit from the frozen ledger; no external package installation is required. From this directory:

```sh
node check-implication.cjs
node check-register.cjs "$UPSTREAM"
```

The implication command checks all 57 schemata and rejects removal of the second row's dominance premise and corruption of the final MP parent. The register command checks the normalized original program hash, covers all 3,812 rows, recovers 264 operations and nine stack entries, and rejects a changed register comparator destination and a changed symbolic copy operand. Numerical tests for the physical table remain those of the frozen protocol-a ledger. The upstream synthesis/authoring evidence is distinct from these checkers.

## Numerical and source anchors

- Canonical machine SHA-256 8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197; the new work does not regenerate a different table.
- Register input SHA-256 024e667ca069ff6a58c492f23ff8b38c8a73ba1306f3ac062655d941ed52edfa.
- PA196 and vendored Foundation code are [immutable construction data](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc). Register and logic outcomes in this directory have new project arguments. No unpublished theorem is designated an external published premise.
- For the exact proof predicate inspect PA196/vendor/Foundation/Foundation, FirstOrder/Arithmetic/Bootstrapping/Syntax/Proof/Basic.lean; Formula/Basic,Functions,Coding; Term/Basic,Functions; FirstOrder/Incompleteness/Definability.lean and StandardProvability.lean; and the source applications listed at the end of each supplement.
