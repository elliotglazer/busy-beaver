# Sources, applications and computations

Version 1.0, 2026-11-27. Read the claims in [the manuscript](pa184.tex) with the status of each input below. Versions and corrections are tracked in [FINDINGS.md](FINDINGS.md). The direct arguments use elementary PA induction, classical first-order proof rules and the arithmetic of naturals, with the local proofs indicated below. No unpublished theorem is used as a qualified published theorem.

## Frozen sources

| ID | Source actually inspected | Role and limit |
|---|---|---|
| S01 | [BusyBeaver revision 88c1fdbb](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc), PA196/ProofSources/PA196/Program.lean, node172 and sites | Exact construction input. Expanding this DAG fixes R independently of any upstream correctness assertion. |
| S02 | Same revision, ZF192/data/source.json and ZF192/data/zf192.tm | Input address templates and binary rows. The final machine is verified directly. The donor's set-theoretic interpretation is irrelevant. |
| S03 | Same revision, PA196/paper/pa196.tex, sections on soundness and completeness, PA196/ProofSources/PA196/Independence.lean and Arithmetic/Transport/InternalConsistency.lean | Unpublished report and software, examined as evidence of the original direction and its references. The source theorem for the original PA196 literal proves nonhalting implies consistency. It does not assert the biconditional for PA184. |
| S04 | [PA209 revision 69d98241](https://github.com/jamesyc/BusyBeaver/tree/69d98241a721ead20b4f0b17df9062950b40fbfe), README.md and its paper/pa209.pdf and §6 source pointers | Historical construction and a reference named in PA196's completeness proof. It is not an independently qualified external theorem; no uninspected final published statement is assumed. |
| S05 | S01, PA196/ProofSources/PA196/ArithmeticSupport/Theory.lean and ArithmeticSupport/Calibration/Foundation.lean; PA196/lake-manifest.json | Definitional anchors. M6.PA.theory : ArithmeticTheory abbreviates Peano on zero, one, plus, times, equality and order with all induction. M6.PA.consistencySentence : ArithmeticSentence is theory.standardProvability.con. The vendored Foundation is the revision inside S01. InternalConsistency.lean identifies its negation with existential Proof theory d qqFalsum. |
| S06 | [Protocol A, edition 2, 9d4be56e](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md) | Release and verification requirements; no mathematical axiom. |

The following paths are relative to PA196/ProofSources/PA196 at S01. The upstream files referenced in K and P were inspected at the displayed revision. Several establish relevant results in their own framework. Inspecting their statements does not discharge their hypotheses or reproduce their arguments for this project.

## Application ledger

| ID | Available, needed and match | Consuming claim and review status |
|---|---|---|
| A01 | Cantor triangular bands are consecutive, and their index and remainder invert p(a,b). Length-delimited lists and nonempty histories use 1+p; raw machine-stack push uses p. Proved in §1 and §4, including p(0,0)=0. | All codings and the scheduler. Direct. |
| A02 | The quotient table has a defined row for every working (state,bit), the startup gives one exact full frame, and every mapped arithmetic/halt instruction and branch matches the expanded source. Witnesses C01–C04. | H_M ↔ H_R, §2. Finite computation. |
| A03 | The 29 protected sparse states retain both rows. On arbitrary valid lengths, the indexed selector crosses exactly r+2 zero separators; arithmetic changes only the selected multiplicity; return scans restore the boundary. Prefix copying, decrement zero and positive, increment through final register, markers and guard are treated in §2. | A02 extends to all finite and nonstandard sizes by induction in PA. Direct. |
| A04 | Determinism and positive macro length yield a bound t+1 on the number of blocks needed to detect a halt at time t. Histories concatenate by primitive recursion. The PA proof of totality for the fixed routines uses induction and coded lists, as described in §2. | Both directions of the physical simulation and the conditional K bridge. Direct. |
| A05 | Formula tags are distinct mod 4, U reverses the paired arguments, and positive compound subcodes and variable labels decrease. Code 0 is truth and I(0,0)=0. A fixed proof replaces this one collapsed implication. | §3 syntactic translation and §4 native zero. Direct. |
| A06 | Code 1 translates to Bit(x₀,x₀). Binary remainder and repeated doubling give its fixed negation. Bounded separation below n uses ordinary parameterized induction with case split on the arbitrary property, so all selected bits have one witness. Handle a=b as names, equal values at distinct names, c=0, failed guard, and binder capture by fresh auxiliaries. | Lemma on native-to-ordinary proof codes, §3. Direct logical proof templates. |
| A07 | Six first-order heads, Peirce-like propositional schema ρ, and guarded separation each have the proof templates in §3. Instantiation, universal introduction, closure-specialization, cut and weakening are uniform operations on proof syntax. The proof-object traversal duplicates earlier premises by a bounded recursion. | D → O in PA. The argument is syntactic, so arbitrary model sizes require no truth predicate. No new Lean proof of this result is asserted. |
| A08 | A proof of each native rule compiles to a word with either an early halt or top B and its original arbitrary stack bottom. The macros L,T,Z and clean offsets are evaluated in §4. Reset neutralizes carried data; positive pointers strictly decrease; candidate 2 or above is eventually reached unless an earlier command halts. | D → H_W, §4. Direct. |
| A09 | At every successful command annotate both top and cache and every stack cell with native proofs. Underflow supplies a proved zero; two different finite annotations may fold to the same stack code. A failing shift forces proof of code 1. | H_W → D, §4. Direct. |
| K01 | Source/FetchDispatch.lean, total, and Source/CommandRegisters.lean, commandConfig. Need clean PC25 to PC3800,3693,50 in all models, exactly n,t,w,0,d,h,0,0,l at the boundary and ordinary Cantor fetch. | §5 K, open project proof. Source steps over standard Nat alone are insufficient for the internal statement. |
| K02 | Source/CommandTransfer.lean, parsed_command_step, Source/AXEffect.lean, full_effect, including AXFullPlan and symbolic head builder. Need successful Shift, MP and AX to preserve the specified data and return in positively many source steps, for every coded command. | §5 K, open project proof. Checking all decoder branches establishes another level of the implementation. |
| K03 | Source/ShiftCommand.lean, halt_of_sum_one, and unique terminal opcode of the expanded R. Need halting execution for a failed parsed Shift. Positive success plus determinism supplies the reverse extraction by t+1. | §5 K, open macro proof; extraction argument is reproduced in §5. |
| P01 | ArithmeticSupport/Calibration/FoundationPAeqCodeOriginalProofTransport.lean, ordinaryPAeq_refutation_transport. Need original induction supplier at possibly nonstandard formula and parameter counts, transporting Foundation's proof checker into Presentation.ordinaryPAeq. | §5 P, open project proof. |
| P02 | Arithmetic/Transport/NumericPAeqRefutationTransport.lean, ordinary_refutation_transport. Needs a model of ordinary PA and IΣ₁, one shared proof-wide environment built from d and qqFvar 0, SourceProofBudget, sequent induction and bottom guard. Arithmetic/Transport/FoundationNativeRefutationTransport.lean composes the two stages as original_provable_refutation_transport. | §5 P, open project proof. Uniform witnesses in that setting cannot be inferred from separate witnesses on individual standard inputs. |
| P03 | The source yields ∃code, verifyValue code = 2. Our result requires a tagged line derivation whose last formula is 1. An internal coding conversion, including parser edge cases, is required, or P may be proved directly. | §5 P, open project proof. A08 supplies the subsequent scheduler bridge independently. |
| T01 | A01–A04 imply the machine/register equivalence. A05–A09 imply D ↔ H_W and D → O. K01–K03 give H_R ↔ H_W. P01–P03 would give O → D. | Theorem 1. Ordinary calibration is explicitly conditional on K and P. A PRA-level proof is unassessed. |

## Reproduce the finite evidence

Install Node with structuredClone support (Node 18 or later). Obtain an intact jamesyc/BusyBeaver checkout at S01, hash the three inputs below, and use its root as UPSTREAM. From this directory run:

```sh
node ../verify184.cjs "$UPSTREAM"
node check-negative.cjs "$UPSTREAM"
```

The first command also reconstructs the 194-state intermediate. The second reruns both positive reconstructions before applying its independent checks and the in-memory mutations. Runtime version and final results appear on its last JSON line. Source parsing uses a restricted grammar for the pinned DAG and compares exact opcodes after incLoop normalization; the independent checker retained with the release supplies a second parser. Input assumptions include integer arithmetic exactly representable in host Number for the bounded table operations, correct JavaScript execution and the file reader. No unbounded tape-element proof is inferred from the finite replay. Large register values never enter these JavaScript enumerations.

| ID | Computation and actual outcome | Reason the proof uses it |
|---|---|---|
| C01 | Expand 3,812 source leaves; match 2,664 arithmetic/halt sites, all 3,810 edges after at most three jumps; independently normalize 2,966 contextual addresses, all distinct, max length 37. | Exhaustively identifies the finite opcode and destination correspondence; zero and positive decrement outcomes are distinct. |
| C02 | 44,181 blank steps yield root 149 at −121, address 100000, G=86, registers [2,0,0,0,0,0,0,0,0], right guard 01111110 and blank tail beyond the file. Exact full support is matched on both sides in the primary validation. | Supplies the actual, not sampled, initial configuration. |
| C03 | 2,966 entries plus 3,810 returns = 6,776 finite-window cases. Check branch, register, exact finite address, head, guard and boundary direction; check 58 protected rows separately. All cases pass. | A03 covers precisely the part of a whole operation outside the window. |
| C04 | Merge compatible prescribed rows from 188 visited/protected sparse states (372 rows). All 368 output rows prescribed; 184 working graph states accessible; unique terminal row (157,0,0,L,184). | Certifies size and totality, and binds the finite replay to the released machine. |
| C05 | Mutations are fed to the semantic parser/replayer without comparison to a frozen expected digest. Missing row rejected. Deleted unique halt yields 1 error; wrong selector operand at contextual site 12 yields 2; source node166 child changed from continueTo3 to continueTo2 yields 4 wrong destinations, first at site 2868, branch zero (15 vs. 30). Forcing immediate halt terminates startup at step 1. | Demonstrates semantic checker sensitivity. These negative controls do not bear on the open all-value mathematical transformations. |

| Artifact | SHA-256 (LF bytes) |
|---|---|
| PA196/ProofSources/PA196/Program.lean | 024e667ca069ff6a58c492f23ff8b38c8a73ba1306f3ac062655d941ed52edfa |
| ZF192/data/source.json, original Git blob contents | 8c258c075daf5e37cea26129d4273b5c1dd12cd4e9d8fc206dde6704bd5f9771 |
| Same JSON parsed and compactly reserialized with final LF | 1c9f17f8c9d7f246ad1792dbded118fea8617768435cd86135486417b0de1a6e |
| ZF192/data/zf192.tm | be1db915a6f40e37a601d3cb54bc0cf0d9597bdf0c75e97098cf4c201c6d5585 |
| ../pa184.tm | 8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197 |
| ../receipt-184.json | 8dc0163562360eddad74107a0da788518390e528892d893ff3736f4df26cf8c9 |
| Historical ../REPORT.md, outside Protocol A scope | 21d50c1707473b9bd65436f59190363a758961e7394d936119fd619bdb6b3df5 |

The researcher-side native replay used a checkout-shaped input directory with the exact source program and tape and semantically equivalent compact JSON. The release coordinator separately read the upstream inputs, rebuilt the table and matched its hash; see the independent audit and the versioned release record.
