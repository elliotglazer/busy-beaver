# PA140 proof audit

The source is R. Gutin's [Fusion archive](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion) at commit `149f332fb84dfb1ba59ae2cac7aed308d2e6c690`. Paths below are relative to its `fusion/` directory.

## Literal input

| File | SHA-256 of the repository bytes |
| --- | --- |
| `machines/PA140/machine.tm` | `1bdad618ca7826da18831bdc4023a4bfa11407c7c1fb709314b627044307ef03` |
| `machines/PA140/word.txt` | `b19139955891808e127d6c9e7a7a1273642124525026eaa91b02c521d32fade0` |

I parsed the eight postfix words into symbolic trees and compared each tree with the expression obtained by expanding the corresponding PA sequent. The lengths are 13, 23, 23, 15, 16, 11, 16 and 16. The paper's eight words agree with the source. Each row uses a strictly positive third parameter, with the additional positive first parameter only in the eighth row. The PA pair is E(x,y), with payload on the left in the inner pair of D. Substituting the ZF orientation would change this program.

The 280 transition keys are each present once. The only edge to the halt label is `44 0 0 L 140`. All 140 states are reachable in the directed graph when both input symbols are allowed independently. This graph check makes no claim that each state occurs on the blank run. I decoded the controller paper's hexadecimal tables as 4 times the destination plus twice the right-direction bit plus the write bit. Its three blocks reproduce all 852 transition records and 24 words of the PA140, Z2_141 and ZF145 source files.

## Logical obligations

1. PA140.tex, Proposition 3.1, translates each witnessed derivation of the target into a proof of 0 = S0 in ordinary PA with cut. The transformation uses fully expanded formulas for unique values and action graphs. The proof generator never evaluates a least preimage or writes a dictionary of the asserted length. Bounds are elementary in the input code and preservation is by bounded induction on checked proof lines. This is the implication needed over EFA to exclude arbitrary bounded halting certificates under Con(PA).
2. Sections 4 and 5 use arithmetic induction in PA to construct a separating congruence. Rejection of a proposed pair supplies a finite derivation identifying the two designated points upon adding it. The resulting maximality argument is applied to a single arithmetic congruence formula. The test operations give uniform separation and induction in the interpreted number domain.
3. Proposition 6.1 treats an internal PA proof, including cut formulas and induction instances of arbitrary internal length. The compiler supplies represented tests on point assignments for the interpreted number structure. The ambient syntax calculations do not require that structure to be standard or to agree with the ambient arithmetic. Primitive recursion for compilation occurs in PA.
4. Theorem 1.1 uses Theorem 1 of the companion *Elementary bounds for three Fusion proof searches*. Only the halting-to-derivation direction needs EFA. A fixed PA proof in the other direction suffices. Numeral instantiation, positive provability introspection and the elementary bounded-run test then yield the uniform numerical conclusion in EFA + Con(PA).

## Scope

The semantic implication in `proof/model/PA140/Converse.lean` uses a proof of nonhalting in Lean's ambient foundation. The arithmetized arguments above are mathematical proofs. No new Lean build or verification of a formalized proof translator is claimed. The result concerns numerical upper bounds and consequently numerical equations. It does not use soundness of PA for arbitrary existential sentences, claim a least possible state count, or assert the full halting-consistency equivalence over EFA.
