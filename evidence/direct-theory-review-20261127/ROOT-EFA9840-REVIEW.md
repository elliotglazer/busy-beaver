# Root review of the EFA9840 mathematical composition

27 November 2026. This is an independent coordinator-agent paper/source review. It does not claim Lean certification, independent human review, or a competitive state record.

## Exact endpoint

The reviewed claim is EFA ⊢ Nonhalt(M9840) ↔ Con(EFA1), with unrestricted ordinary first-order proof syntax and literal, uncompressed binary tape histories. EFA1 has binary exponentiation, the nine successor/arithmetic/order axioms, and full bounded induction with parameters. Its theory definition matches Avigad's *Number theory and elementary arithmetic*, printed page 260, in the [author's paper](https://www.andrew.cmu.edu/user/avigad/Papers/elementary.pdf). This source comparison identifies the presentation; no external consistency or conservation theorem is used in the machine calibration.

The 9,840-state table has SHA256 73badcc9e8093869eaa094af2d407bf9d4bc72a5876e8ff3f9f2ba97522d8f47. The final release manifest must supply the corrected paper and export-receipt hashes. The old EFA303 equivalence is not promoted by this review.

## Syntactic proof maps

I read rules.py, the complete manuscript and all 61 appendix clauses, and compared them with the pinned ordinary named-variable theory data.

The bounded universal rule requires a shifted outer term. This excludes the new bound index zero while retaining every other parameter. The induction base uses Plug(0), which removes the induction-variable slot; its successor step uses Keep(S(v0)), which retains all other slots. The order axiom shifts both outer terms before introducing its existential witness.

The auxiliary action rules are proved on well-formed inputs. Some raw auxiliary instances are untyped, but proof constructors have the required formation premises, and MP obtains a well-formed major implication from the preceding theorem induction. Different constructor tags and fixed argument arities prevent malformed raw data from yielding extra axioms.

The forward proof translator carries a name-to-index context. Both MP premises use the same context; GEN(i) changes the child context by assigning i to zero and shifting the other images. This handles arbitrary source generalization labels and shared proof references through explicit unfolding. The UI substitution identity follows by structural recursion and the source free-for condition. The reverse renderer uses fresh names and the explicitly printed UI/GEN/distribution/MP alpha-conversion derivations. Propositional composition and deduction introduce no undischarged-assumption GEN. Fixed open arithmetic axioms give arbitrary term instances by fresh renaming, closure and instantiation. These are syntactic constructions, without truth evaluation or cut elimination.

## Elementary resource bounds and physical implementation

Input proof labels can be as large as the numerical code p, so unary-index expansion is counted. Unfolded proof branch depth and the number of tree nodes are bounded separately. Repeated fixed-degree syntactic recoding has a fixed-height elementary bound; this does not evaluate nested exponentiation terms. Shortlex enumeration then adds a fixed number of exponentials, and writing the full rectangular physical history adds another fixed exponential. The stated E10 envelope has fixed height. The checks and loop invariants are bounded syntactic assertions once these arrays are bounded.

Every candidate trial consumes finite input selectors and parameters. All other loops consume a finite source stack, ROM cursor or expected string. The paper gives explicit polynomial trial-space, VM-time and tape-time bounds. Thus an earlier malformed word cannot trap the enumeration. A successful finite script discharges the pending-goal tree exactly; the converse reconstructs that tree without treating a local certificate as a full run.

I previously reproduced the complete literal table from isolated ROM inputs, checked all 34,224 binary local windows, the quotient and the exact 1,946,757-step initialization, and independently parsed every table row. The arbitrary-stack claim uses the carry/shift/return invariant, rather than the 940 representative stack fixtures. The left guard permits the initializer's farther-left garbage. Each simulated instruction takes positive physical time, so a T-step halting rectangle permits bounded reverse extraction in at most T+1 simulated instructions.

The final release replays must additionally bind the last read-window guard and five deliberate compiler mutations. These control updates do not change the literal table.

## Artifact correction and visual review

Root rendered and inspected all 15 pages of the initially frozen final PDF fbae772c051ba4e597273c3be44ccc55e08eb9e3e9f9d61cdb289c14fc99f9bc, including the complete clause appendix. No clipped formulas, overlapping text or missing glyphs were observed.

A subsequent byte-level check found a real binding error: the paper and export receipt called the LF-normalized spec hash 7b8b2c86776a2e01e773e5586bd789ec26f7501e64ce5c1d6fd283159f0009c3 the file hash, but the archived CRLF file has SHA256 68c9ea5307d243d81dd75496945ecfb73a73f3da39a35e46d0b09d7ecd690eaf. All 70 original frozen files and their manifest were preserved before requesting correction. The JSON values, rules, literal table and mathematical argument are unaffected. A release may proceed only after the receipt and paper identify the exact-byte versus normalized hashes correctly and the final PDF/artifact checks pass.

## Conclusion

The mathematical composition is accepted at conventional paper-proof scope for the stated ordinary binary-power EFA presentation. The exact final artifact binding is a separate closure condition, recorded in the eventual release receipt. No EFA303 internal theorem, Q result, or smaller-backend correctness claim follows from this review.
