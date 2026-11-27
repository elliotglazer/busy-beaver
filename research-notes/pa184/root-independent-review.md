# Archival status note

The following is the root review written before the Protocol A publication audit. Preserve its original verdict as historical evidence. Protocol A subsequently required a fuller project argument for the unpublished inherited PA196 forward transport and register-command contracts. See the current machine README and forthcoming findings ledger for the release status. No counterexample to the literal table is asserted by that documentation finding.

---

# Independent review of PA184

Reviewed on 2026-11-27. This is a paper proof with a separate executable implementation certificate. It is not a Lean verification of the new 184-state table.

## Statement and exact machine

Let M be the literal table in pa184.tm in this directory. It has working states 0,...,183, halt label 184, start state 0, and 368 transitions. The tape is binary, doubly infinite, and initially entirely zero. A transition writes, moves one cell, and changes state. The unique transition into the halt label is:

    157 0 0 L 184

Its SHA-256, with LF line endings and a final newline, is:

    8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197

Write H_M for the ordinary arithmetic assertion that M has a coded finite halting computation from that blank initial configuration. Use finite sequence codes with PA-provable coding and decoding, such as the Cantor-cons histories in the pinned ZF192 paper. Write Con(PA) for absence of an ordinary first-order PA proof of falsity, with unrestricted formula complexity and the ordinary PA induction schema.

The conclusion of this review is the paper theorem

    PA proves H_M iff not Con(PA).

By classical logic, PA also proves nonhalting of M iff Con(PA). Both implications are internal PA statements. They do not assume Con(PA), standardness of a proof code, or soundness of PA.

## Pinned inputs and independent finite reconstruction

All upstream references below are in jamesyc/BusyBeaver at commit

    88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc

The manifest binds the exact ZF192 literal table, its contextual-address source, and PA196/ProofSources/PA196/Program.lean. The independent verifier parses the PA196 DAG anew, flattens it, derives its control graph from its tree paths, reconstructs the moved macro addresses, applies the row changes, and constructs the quotient table. Its target is the complete final literal table, not just a state count or an intermediate machine.

Checks performed independently by the root reviewer:

- 3,812 PA196 source sites and 2,664 arithmetic/halting sites.
- 2,966 contextual addresses.
- Exact equality of all 2,664 arithmetic/halting instructions under their order correspondence.
- All 3,810 contracted outgoing arithmetic edges.
- At most three unconditional jumps before an arithmetic/halting site.
- 6,776 complete entry/return window calculations, maximum 142 steps each.
- All 58 rows of the 29 protected engine, selector, and return states preserved up to state renaming.
- 44,181 literal startup steps, with the complete tape equal to the original checkpoint.
- All 368 quotient rows prescribed, without arbitrary completion.
- Exactly 184 graph-reachable working states.
- The unique final halt transition shown above.

The independent reconstruction gives the same SHA-256 as the construction agent.

The executable certificate proves finite implementation facts. The next sections explain why these facts suffice for the internal arithmetic theorem; finite tests alone would not do so.

## Boundary conventions and the universal register argument

Use relative coordinate 0 at the address root. Canonical address bits, complemented, occupy coordinates 0,-1,...; remaining cells down to the gate are ones. The right guard at coordinates 1 through 8 is 01111110. The two gate cells at -G and -G-1 are zero, with G at least 39. Reading left from -G-2, the nine registers have blocks 1^(v+1)0; the tail beyond them is zero. The finite right tail beyond coordinate 8 is arbitrary.

The root verifier's array indices 0,...,46 represent coordinates -38,...,8. An arithmetic entry stops at coordinate -38, in its designated selector, before reading that padding cell. The register return starts at coordinate -37, in success state 117 or zero state 129 before quotient renaming; coordinate -38 is 1.

The construction agent's checker instead performs one more outward step and cuts at -39, then resumes at -38. Both conventions are equivalent: every address has length at most 37, all relevant selectors have the row (1,L,same selector), and states 117 and 129 have (1,R,same state). The omitted outward and inward padding steps have fixed effect and do not change an address or register.

The protected rows are exactly those of the pinned ZF192 seven-state arithmetic engine, its selector chains, and its two padding returns. The proof in ZF192/paper/zf192.tex, sections "Implementation of the register instructions" and "Simulation of the register program", is arithmetic. In particular:

1. A selector counts zero separators and crosses intervening ones, selecting register r using the chain entry r+2.
2. A zero decrement leaves all register values and the gate fixed.
3. An increment or a positive decrement changes only the selected value, moves the gate one cell to the left, and preserves the zero tail.
4. The shared return scan uses a moving zero marker. Its paths for 1, 01 and 00 are literal row identities; induction on block length, followed by the fixed finite number of register blocks, proves termination and the stated result.
5. Return scans cross arbitrary padding consisting of ones.

These inductions are available in PA for every internally coded register vector and gate distance. They do not use ZF axioms. The finite decoder paths read only their fixed window and therefore apply to arbitrary tapes outside it. Combining the row identities and the block inductions with those paths gives a positive-length simulation block for every contracted nonhalting source instruction. Each such block contains no halt. The designated halt instruction reaches label 184.

The startup replay reaches root 149 at absolute head coordinate -121 with 186 ones, gate distance 86, address 100000, and registers (2,0,0,0,0,0,0,0,0). This is contextual site 22 and PA196 site 25. Register indices here are those of the PA196 Program DAG and the contextual source; no additional register permutation is being assumed.

## Internal equivalence of the literal machine and the register search

Let R be the unchanged PA196 register program, started at site 25 with register 0 equal to 2 and the other eight registers zero.

PA can verify every finite decoder calculation and the fixed startup. PA proves the universal register lemma by the inductions above. Induction on a coded source computation concatenates those simulation blocks into a literal tape computation. Thus PA proves that a source halt implies H_M.

For the other direction, suppose a literal halting history has length t. PA can construct t+1 successive contracted source instructions unless it first reaches the source halt instruction. Each nonhalting instruction contributes at least one tape step and excludes halting within its simulation block. If none reaches the halt instruction, concatenation yields a nonhalting tape prefix longer than t. Determinism contradicts the given literal halting history. Pure source jump chains have length at most three, as checked separately, so contraction cannot hide an infinite jump-only computation. This is a PA argument on coded finite histories, including nonstandard histories in an arbitrary PA model.

Consequently PA proves H_M iff R halts from its stated initial configuration.

## Ordinary PA refutation implies source halting

This direction is inherited from the exact unchanged PA196 mathematical program, not from a new assertion that its native calculus is "PA strength."

The pinned PA196 paper's Completeness lemma states that PA proves: if PA has an ordinary refutation, then R halts from the clean store. It explicitly translates ordinary PA refutations to the present numerical calculus and to command words, and proves scheduler coverage internally.

Exact source anchors are:

- PA196/ProofSources/PA196/Arithmetic/Transport/InternalConsistency.lean,
  pa_proves_no_refutation_consistency.
- PA196/ProofSources/PA196/Arithmetic/RefutationMachine.lean,
  refutation_implies_literal, via refutation_root_two_halts.
- PA196/ProofSources/PA196/Independence.lean,
  pa_proves_nonhalting_consistency.

The first statement relates the native refutation predicate to M6.PA.consistencySentence. The last explicitly concludes that same ordinary consistency sentence. The source program and the start register vector used by the intermediate source trace are those checked here. The new decoder changes neither the native axiom constructors nor the mathematical proof-search commands.

Combining this internal source implication with the preceding simulation gives PA proves not Con(PA) implies H_M.

## Source halting implies an ordinary PA refutation

This additional reverse argument uses proof codes, not a uniform truth predicate.

### Syntactic translation

Let Bit(i,n) mean that bit i of the natural number n is 1. Use ordinary PA definitions of exponentiation and binary digits, or a conservative definitional extension with its PA-provable totality lemmas.

Translate each native formula recursively on its numerical code:

- E(a,b) becomes x_a = x_b.
- M(a,b) becomes Bit(x_b,x_a).
- Implication and universal quantification become the corresponding ordinary logical operations.
- Code 0 becomes the closed truth formula 0=0.

All children of a positive compound code are smaller than that code. The exceptional constructor identity I(0,0)=0 is handled by the fixed ordinary proof that truth is equivalent to truth implying truth. In an inference involving this identity, insert the appropriate direction of this equivalence. Code 1 becomes Bit(x_0,x_0), whose negation PA proves.

The index bound for decoded formulas says that every label in formula code c is below c. For c=0 the translation is closed, so there are no such labels. Fresh auxiliaries for arithmetic definitions are always chosen above all labels used in the surrounding formula. Translation and fresh-variable selection are primitive recursive, and PA proves their totality and syntactic properties.

### Logical heads and the guarded gate

Every unguarded logical/equality head translates to a fixed first-order proof template. The restricted rho8 is a propositional tautology; its numerical restriction poses no soundness issue.

For the gate F(a,b,c), the successful numerical guard is c different from a and b. Its constituents are equality vacuity, membership vacuity, and pointed separation. The two vacuity statements have ordinary first-order proofs since x_c does not occur in their atoms.

Let phi be the translation of formula code c. It has no x_c. The remaining task is to produce a PA proof of the pointed separation formula. PA proves, for each syntactically supplied arithmetic formula psi and each n,

    there exists s < 2^n such that, for every x < n,
    Bit(x,s) iff psi(x).

Here psi may have arbitrary quantifier complexity and parameters. The proof is the ordinary PA induction instance for the displayed property of n. At the successor step, excluded middle for psi(n) chooses s or s+2^n. Existing bits are unchanged. This is a uniform primitive-recursive procedure producing PA proof codes from the syntactic code of psi; it does not assert a satisfaction predicate for all psi.

If a and b are distinct labels, keep x_a=u fixed and let the free point have value x_b=v. Set n=u+v+1 and instantiate

    psi(x) := (x=v or Bit(x,u)) and phi(x),

where x substitutes for the occurrences of x_b in phi. Every bit of u and the point v lies below n. Bits of the witness above n vanish. Therefore the witness contains the point whenever phi(v) holds, contains every member of u satisfying phi, and has only members satisfying phi. These are the gate's two universally quantified membership implications and its pointed condition. Distinct labels may have equal values; the same proof covers that case.

If a=b as labels, the universal quantifier inside the separation clause rebinds both occurrences. Its source antecedent becomes Bit(x,x), which PA refutes. It remains to supply a witness whose members satisfy phi and which contains the free point v when phi(v) holds. Use s=2^v if phi(v), and s=0 otherwise. The two cases give a uniform PA proof template. This label-collision case must not be treated as though x_a remains free inside the quantifier.

If the numerical guard fails, the command emits code 0, so the proof of truth suffices. The code-bound freshness condition and the two label cases exhaust all gate instances. Eliminating the fixed arithmetic definitional extension returns ordinary PA proof codes.

### Annotating commands and extracting a refutation

Maintain ordinary PA derivations for the translated top, cached formula, and stack entries. If the chosen Hilbert presentation uses closed formulas only, use universal closures. Modus ponens on closures is implemented by specialization to common variables, the ordinary MP step, and universal closure of the conclusion. Generalization is implemented by the corresponding effective proof operation. These are primitive-recursive syntactic operations with correctness provable in PA.

Represent a stack annotation by a finite list of formulas and their proofs whose Cantor fold is the actual stack number. The zero tail is annotated by truth. The identity pair(0,0)=0 does not require unique list annotations: both the empty annotation and extra truth entries are harmless. Unpairing a nonempty annotation exposes its first proof; zero-stack underflow returns the fixed proof of truth.

Initialization satisfies the invariant. AX inserts the logical/gate template proofs, a generalization of the cached proof, and the saved top proof. Successful MP inserts a proof step; a failed match emits truth. SHIFT transfers existing proofs and pops a proved stack entry. The offset and candidate counters do not need proof annotations.

At a halting SHIFT, t+h=1. Thus t=1 or h=1, and the annotation gives a PA proof of the universal closure of Bit(x_0,x_0). Specialize and append PA's proof of its negation, producing an ordinary refutation.

To connect a source halt to a command halt without assuming source execution can simply be inverted, use the pinned Source/CommandTransfer.lean theorem parsed_command_step and its elementary macro proofs. Every successful parsed command, including fetch and operand consumption, produces a positive-length nonhalting source segment returning to the command boundary. These contracts are primitive arithmetic inductions and have the same PA formalization as the source macros. Given a source halting history of length N, N+1 successive successful abstract commands would construct a longer nonhalting source prefix. Determinism therefore forces an abstract command failure first. The exact command equations make SHIFT with t+h=1 the only failing command.

Induction on this finite command history constructs the proof annotations and final refutation internally in PA. It uses neither consistency of PA nor semantic soundness of the native calculus. Together with the literal-to-source implication this proves PA proves H_M implies not Con(PA).

## Review outcome

The literal implementation and the paper-level internal proof meet the PA184 part of the active goal. The attached verifier certifies the finite implementation facts; the uniform engine induction, ordinary-proof compiler and inherited completeness argument are the mathematical part of the paper proof. This does not assert that the new reverse proof or new table has been formalized in Lean.

The Q218 requirement is separate and remains open.
