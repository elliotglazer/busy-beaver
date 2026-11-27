# PA184 2.0 candidate dependency and computation inventory

The complete paper is [pa184-v2.tex](pa184-v2.tex). The references below pin implementation data and provenance. Every mathematical implication used by Theorem 1 has a project argument in the manuscript. The finite inputs are read as literal data. Independent review status is recorded in [FINDINGS.md](FINDINGS.md).

## Original inputs and previously checked applications

The original row identifiers also occur in the [version 1.0 inventory](../protocol-a/INVENTORY.md). References to A01–A09 and C01–C05 keep their earlier meanings. The older dependency names K01–K03 are discharged in Section 5. P01–P02 are replaced by the direct proof in Sections 6–8; Appendix B supplies the elementary HFS sequence and fixpoint facts used in Section 8. The additional comparison with the particular historical verifier is independent of the direct route. Original source names and dates are preserved below.

| ID | Input or checked property | Application |
|---|---|---|
| S01 | [BusyBeaver revision 88c1fdbb](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc), PA196/ProofSources/PA196/Program.lean, node172 and sites | Exact construction input. Expanding this DAG fixes R independently of any upstream correctness assertion. |
| S02 | Same revision, ZF192/data/source.json and ZF192/data/zf192.tm | Input address templates and binary rows. The final machine is verified directly. The donor's set-theoretic interpretation is irrelevant. |
| S03 | Same revision, PA196/paper/pa196.tex, sections on soundness and completeness, PA196/ProofSources/PA196/Independence.lean and Arithmetic/Transport/InternalConsistency.lean | Unpublished report and software, examined as evidence of the original direction and its references. The source theorem for the original PA196 literal proves nonhalting implies consistency. It does not assert the biconditional for PA184. |
| S04 | [PA209 revision 69d98241](https://github.com/jamesyc/BusyBeaver/tree/69d98241a721ead20b4f0b17df9062950b40fbfe), README.md and its paper/pa209.pdf and §6 source pointers | Historical construction and a reference named in PA196's completeness proof. It is not an independently qualified external theorem; no uninspected final published statement is assumed. |
| S05 | S01, PA196/ProofSources/PA196/ArithmeticSupport/Theory.lean and ArithmeticSupport/Calibration/Foundation.lean; PA196/lake-manifest.json | Definitional anchors. M6.PA.theory : ArithmeticTheory abbreviates Peano on zero, one, plus, times, equality and order with all induction. M6.PA.consistencySentence : ArithmeticSentence is theory.standardProvability.con. The vendored Foundation is the revision inside S01. InternalConsistency.lean identifies its negation with existential Proof theory d qqFalsum. |
| S06 | [Protocol A, edition 2, 9d4be56e](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md) | Release and verification requirements; no mathematical axiom. |
| A01 | Cantor triangular bands are consecutive, and their index and remainder invert p(a,b). Length-delimited lists and nonempty histories use 1+p; raw machine-stack push uses p. Proved in §1 and §4, including p(0,0)=0. | All codings and the scheduler. Direct. |
| A02 | The quotient table has a defined row for every working (state,bit), the startup gives one exact full frame, and every mapped arithmetic/halt instruction and branch matches the expanded source. Witnesses C01–C04. | H_M ↔ H_R, §2. Finite computation. |
| A03 | The 29 protected sparse states retain both rows. On arbitrary valid lengths, the indexed selector crosses exactly r+2 zero separators; arithmetic changes only the selected multiplicity; return scans restore the boundary. Prefix copying, decrement zero and positive, increment through final register, markers and guard are treated in §2. | A02 extends to all finite and nonstandard sizes by induction in PA. Direct. |
| A04 | Determinism and positive macro length yield a bound t+1 on the number of blocks needed to detect a halt at time t. Histories concatenate by primitive recursion. The PA proof of totality for the fixed routines uses induction and coded lists, as described in §2. | Both directions of the physical simulation and the conditional K bridge. Direct. |
| A05 | Formula tags are distinct mod 4, U reverses the paired arguments, and positive compound subcodes and variable labels decrease. Code 0 is truth and I(0,0)=0. A fixed proof replaces this one collapsed implication. | §3 syntactic translation and §4 native zero. Direct. |
| A06 | Code 1 translates to Bit(x₀,x₀). Binary remainder and repeated doubling give its fixed negation. Bounded separation below n uses ordinary parameterized induction with case split on the arbitrary property, so all selected bits have one witness. Handle a=b as names, equal values at distinct names, c=0, failed guard, and binder capture by fresh auxiliaries. | Lemma on native-to-ordinary proof codes, §3. Direct logical proof templates. |
| A07 | Six first-order heads, Peirce-like propositional schema ρ, and guarded separation each have the proof templates in §3. Instantiation, universal introduction, closure-specialization, cut and weakening are uniform operations on proof syntax. The proof-object traversal duplicates earlier premises by a bounded recursion. | D → O in PA. The argument is syntactic, so arbitrary model sizes require no truth predicate. No new Lean proof of this result is asserted. |
| A08 | A proof of each native rule compiles to a word with either an early halt or top B and its original arbitrary stack bottom. The macros L,T,Z and clean offsets are evaluated in §4. Reset neutralizes carried data; positive pointers strictly decrease; candidate 2 or above is eventually reached unless an earlier command halts. | D → H_W, §4. Direct. |
| A09 | At every successful command annotate both top and cache and every stack cell with native proofs. Underflow supplies a proved zero; two different finite annotations may fold to the same stack code. A failing shift forces proof of code 1. | H_W → D, §4. Direct. |
| C01 | Expand 3,812 source leaves; match 2,664 arithmetic/halt sites, all 3,810 edges after at most three jumps; independently normalize 2,966 contextual addresses, all distinct, max length 37. | Exhaustively identifies the finite opcode and destination correspondence; zero and positive decrement outcomes are distinct. |
| C02 | 44,181 blank steps yield root 149 at −121, address 100000, G=86, registers [2,0,0,0,0,0,0,0,0], right guard 01111110 and blank tail beyond the file. Exact full support is matched on both sides in the primary validation. | Supplies the actual, not sampled, initial configuration. |
| C03 | 2,966 entries plus 3,810 returns = 6,776 finite-window cases. Check branch, register, exact finite address, head, guard and boundary direction; check 58 protected rows separately. All cases pass. | A03 covers precisely the part of a whole operation outside the window. |
| C04 | Merge compatible prescribed rows from 188 visited/protected sparse states (372 rows). All 368 output rows prescribed; 184 working graph states accessible; unique terminal row (157,0,0,L,184). | Certifies size and totality, and binds the finite replay to the released machine. |
| C05 | Mutations are fed to the semantic parser/replayer without comparison to a frozen expected digest. Missing row rejected. Deleted unique halt yields 1 error; wrong selector operand at contextual site 12 yields 2; source node166 child changed from continueTo3 to continueTo2 yields 4 wrong destinations, first at site 2868, branch zero (15 vs. 30). Forcing immediate halt terminates startup at step 1. | Demonstrates semantic checker sensitivity. These negative controls do not bear on the open all-value mathematical transformations. |

## New linked applications

The source/consumer identifiers below name the standalone manuscript snapshots in [interpretation-work](../interpretation-work/). Their complete mathematical arguments appear in the corresponding section of the 2.0 manuscript.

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

R01–R04 appear in Section 5, P11–P13 in Section 6, P14–P16 in Section 7, P17–P18 in Section 8, and P19 in Section 9. P20 is Appendix B. W01 is Appendix C. The exact logic template input is the JSON file below. The internal ordinary proof node is the HFS singleton sequent of qqFalsum with the ten-tag Proof.Basic.Phi predicate of the pinned vendor tree. The proof uses the arithmetical graph coding and its least-stage semantics as specified in Section 8; there is no use of standard-model soundness.

## Reproduce the checks

Use Node 18 or later and a checkout of jamesyc/BusyBeaver at 88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc. From this candidate directory in a Unix shell set UPSTREAM to the checkout root and run:

```sh
node check-assembly.cjs
node ../verify184.cjs "$UPSTREAM"
node ../protocol-a/check-negative.cjs "$UPSTREAM"
node ../interpretation-work/check-implication.cjs
node ../interpretation-work/check-register.cjs "$UPSTREAM"
```

The negative controls mutate one parse or transition at a time and compare semantic outputs. The register checker first verifies the unmutated program hash, then mutates an in-memory comparator destination and a symbolic AX operand. The implication checker verifies all 57 rows, rejects an omitted dominance premise and rejects the wrong MP parent. The physical checker reports wrong contextual destinations and missing/incorrect halt behavior directly. All finite executions assume correct file reading, JavaScript arithmetic on the bounded values and literal implementation of the programs. The physical checker also verifies the protected rows separately from the 6,776 windows.

| Artifact | SHA-256 (LF bytes) |
|---|---|
| PA196/ProofSources/PA196/Program.lean | 024e667ca069ff6a58c492f23ff8b38c8a73ba1306f3ac062655d941ed52edfa |
| ZF192/data/source.json, original Git blob contents | 8c258c075daf5e37cea26129d4273b5c1dd12cd4e9d8fc206dde6704bd5f9771 |
| Same JSON parsed and compactly reserialized with final LF | 1c9f17f8c9d7f246ad1792dbded118fea8617768435cd86135486417b0de1a6e |
| ZF192/data/zf192.tm | be1db915a6f40e37a601d3cb54bc0cf0d9597bdf0c75e97098cf4c201c6d5585 |
| ../pa184.tm | 8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197 |
| ../receipt-184.json | 8dc0163562360eddad74107a0da788518390e528892d893ff3736f4df26cf8c9 |
| Historical ../REPORT.md, outside Protocol A scope | 21d50c1707473b9bd65436f59190363a758961e7394d936119fd619bdb6b3df5 |

Snapshot hashes for research components follow. The integrated candidate changes introductory/status text, the explicit label-zero vacuity sentence, notation macro names and cross-references. The hash of each standalone source is given for comparison with the earlier research record.

| File under ../interpretation-work | Bytes | SHA-256 |
|---|---:|---|
| P03-verifier.tex | 8180 | `7b172b8c77f8aa98fefe9fce571c1d9193cc0d5634797af7590baaabca4c43dc` |
| finite-ordinal-interpretation.tex | 11428 | `06d72516f73c5626c031e4f30b03dcbbce5a6d1210756ca39ad6920145560b34` |
| native-first-order.tex | 17647 | `8b7f876b64c6267ca724e7bbb422eca2f6d9d828194606180c958c79d84acef1` |
| foundation-refutation.tex | 18633 | `92c8028bba04c8392338d9d38a65f6e4c0e3d542c65fd7a2163eb3921e174a2a` |
| check-implication.cjs | 2920 | `3ec00ae4ee9dc0a1dc9139643f63b602ca85ed5e31ade012d10e0de04a359f0f` |
| implication-templates.json | 5521 | `e585e7b7c5992aa08e9c2e4cdf043f9bf779167c3f50d393f41ab36a3ceb0dc6` |
| register-commands.tex | 15525 | `3d530003335c4c556e73a7af8249d4025e9a27d05489c9c9b35050e1e5b2cd87` |
| PRA-witnesses.tex | 12522 | `7b33966459514729e46c0ae541281e9bc43ebe7a6875f7bff8f37fdd8fce0496` |
| check-register.cjs | 7662 | `bcdf95cf8e315f342290f6f1d52362c265fb6aad18d3830af00be5c9e656b409` |
| foundation-soundness-emitter.tex | 10974 | `f5231887ec643d2ecc922f144aab068a3f900e7ae443bcb0e172ebfea8937232` |
| INVENTORY.md | 8029 | `0de30e349aae8fa3955ed5136c53222de7ab16dabf1702957c058ade962e6a4e` |
| FINDINGS.md | 5008 | `0fb34d8a1c7d551ead86521bab5e48b342090dc86f94815abfe442ec859abf6a` |

Historical source/proof notes and initial failed attempts are retained in the [first findings ledger](../protocol-a/FINDINGS.md). Protocol A edition 2 is pinned at [9d4be56e](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md).
