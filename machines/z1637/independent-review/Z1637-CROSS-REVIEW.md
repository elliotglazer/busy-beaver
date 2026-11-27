# Z1637 source and implementation review

## Verdict and scope

No mathematical defect found in the reviewed Z1637 construction. The ordinary-Z endpoint, new record semantics, fixed initializer, literal row projection and PRA witness transformations are accepted at the written-proof scope described below. This is not a Lean verification or a fully printed formal proof.

This review independently checks the Z-specific integration and replays its exact source snapshot. The reviewer authored the generic EFA VM optimizations reused here; this is therefore not an independent authorship review of that generic library in isolation. The Z author separately reviewed those library changes in the EFA2049 and EFA1988 review packets. The present review checks the Z binding, six-field case, complete startup and ordinary-Z proof afresh.

Reviewed input snapshot: 24 files, INPUTS.json SHA256 `7372cfe58301b094292257c56518c16454590b1e7bfc4ef7ad111441390443e1`. All program dependencies are copied locally under inputs/ with their original relative layout. Source files and earlier releases were not changed.

## Exact endpoints

- Literal table: `086fbda84c54c51a160351b15499d4232c2affbcf21db77c0d9d52dfb49597ec`; 1,637 working states, start 0, halt 1637, 3,274 deterministic binary rows.
- Projection map: `beee04425d390010497abb080805c6bf5b1f5a21e1adc2f14fe56e4426aeab54`.
- New proof note: `4d5636b682fa9cbe50e285adbe6d632e069e44540ab163aa777a0021333d3863`.
- Dense initializer note: `70442c2c8afed800aec02a3faa477f31df26102a4478705598dfc861e687b385`.
- Frozen ordinary manuscript: `6eaa2b3387dd1cfbed41b3e8ed41a8d8b184ea34d95c49600d9c3957da2f00dd`.
- Frozen named clauses: `fc6da192b750dd32f13e5f0c7eba8965ccc1d6eb8c983e2f3cb3989a0d513c4a`.
- Generic VM: `59b1ed8fedd7228184e2b31a373df70030630e237b22415c59a2c1a49f8359f1`.

The theory is classical first-order Zermelo set theory with Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Foundation and unrestricted parameterized Separation. Neither Choice nor Replacement is added. The predicate is ordinary finite Hilbert refutability, not merely refutability in an uncalibrated Horn fragment.

## Ordinary proof transport

I read the frozen ordinary-predicate and typed-calculus sections and inspected all 46 clauses in rules.mjs. Closed nonlogical instances translate to open instances by identity universal instantiations; open instances translate back by generalizing their free variables. Equality axioms suffice for the relational language. Separation permits arbitrary formulas and parameters, with the witness variable absent freely and the three displayed labels pairwise distinct. No bounded-Separation restriction was inserted.

Typed constructor tags are injective at each expected sort. Sharing tags across sorts does not permit a theorem judgment to be read as an auxiliary judgment. The formation induction supplies well-formed theorem arguments. Auxiliary soundness only needs well-typed arguments, which is correctly distinguished from an unjustified blanket claim about all raw fields. The substitution clauses cover identity, vacuity and safe binder descent. Ordinary formulas use literal free-for substitution; no elimination of arbitrary logical cuts is assumed.

Traversing an ordinary proof list gives a finite ground clause derivation using structural side-condition derivations. Conversely a ground theorem derivation gives an ordinary proof list. Repeated earlier lines may be unfolded; their finite branching/depth bound is primitive recursive. This is compatible with PRA and needs no truth predicate, semantic soundness or reflection principle. The new compiler preserves these exact clauses and their named goal, as checked independently against the explicit constructor-shape list.

## Uniform record and reset invariants

The seven opcode words are prefix-free. Raw unary distance 0^d1 is consumed outside the opcode decoder in both run and skip; its terminator cannot be mistaken for an opcode or record boundary. Each actual distance satisfies 0 <= d < k <= 6. There are no phrase or raw-tree opcodes in the winning machine.

A parse consumes exactly the first complete tree by the outstanding-position invariant. Newly parsed fields form x_(k-1)...x_0 W. Skipping d fields and reading the selected y yields pool B, stash reverse(A y), temporary reverse(y). Moving temporary onto expected and stash back onto pool restores A y B completely, empties the scratch stacks, and prepends precisely y. Since d < k, old W is never parsed or modified. This includes k=0 records, d=0 uses, asymmetric fields and repeated uses; no bounded field-size assumption enters the argument.

Q removes one complete pending tree because complete binary-tree words are prefix-free. G prepends the stipulated premise, and reverse premise order preserves intended scheduling. Successful record induction gives the intended node script; reverse pending-child annotations recover a finite derivation when the pending list empties.

Rejection clears every variable work word except the cursor. Counter increment and setup do not inspect that cursor. The nonempty initial goal forces dispatch to clear it and copy the persistent ROM before any selector. The counter's carry-past-end branch appends a zero and enumerates the next length, not an erroneous successor numeral. Pool and partially restored fields are cleared before the next trial. Therefore arbitrary rejected partial inputs cannot leak state.

## Complete physical replay and rebuild

I ran pool-semantic.mjs and pool-independent.mjs from the fresh snapshot. The latter uses signed-coordinate sets and compares the folded literal row on EVERY startup and local-window step; it does not use cover() or foldPartial() to obtain its row mask.

Results: 46 records, 2,704 primitive operations, 276 complete-record cases, 552 malformed/truncated rejections, 252 field restorations, 24 parse/suffix cases, 30 reset continuations, seven ordinary-Z fixtures and a zero-variable toy fixture. All passed.

The literal replay passed 69,379,705 startup transitions, then two boot moves, 12,160 instruction-entry windows, 187 feasible return windows and 816 live core cases. The canonical file has 5,874 logical cells at home -5895, with both guard bits and right exterior zero. The byte-array rebuild independently counted 736 harmless ones left of the guard.

The mask contains 3,354 rows: 1,877 startup/boot, 691 entry, 393 return and 393 core. Its SHA256 is `23b6a1bfe55ebe79e15f544ecdd7e9eff23caf8f668b7012baaa6b9c64357887`. All 1,637 final working classes occur; exactly one covered row enters halt. The map sends only covered working states to working states; uncovered rows make no claim. Pre-read window bounds and neighbor-bit preservation are checked. The unbounded file proof establishes that all live configurations fall into these families.

A separate winner-only rebuild used the dense-loader byte-array simulation plus cover/foldPartial and reproduced the exact table AND complete integer map. The raw composition is printer 988 + converter 125 + body 936 = 2,049 states. The two folds give 1,645 and 1,637, with the latter using reverse order. An intentionally corrupted first write is rejected immediately by the independent row comparison. No full pricing grid was rerun, since optimality is not part of the theorem.

## PRA witness bounds and literal histories

Across a length-L trial all parsed input totals at most L, including the retained pool suffix. The fixed clause-token multiplier bounds all generated premises, and the stated quadratic S bounds temporary, stack and outstanding data as well. Each loop consumes a bounded source; at most six field skips occur per splice. The note's polynomial 10000(R+95+1)^3(L+3)(S+40)^2 dominates the VM scans followed by the linear physical cost, with R=5862. Fewer than 2^(L+1) earlier candidates and the fixed startup give an explicit primitive recursive forward time bound.

For the reverse, startup plus at most t+1 VM operations uses files of size at most 5874+t+1 and linear per-operation physical work. Every VM instruction has positive physical duration. If no actual acceptance occurs, this expansion covers the purported time t with a working image; the literal terminal row then contradicts deterministic row comparison. This supplies a bounded extraction of the actual accepting candidate and the ordinary proof. Earlier-than-startup halting is separately excluded by the complete fixed trace.

The assertions used are primitive recursive finite-string, tree, counter and transition predicates. Quantifier-free induction in PRA applies to their characteristic functions. This proof does not rely on an unbounded induction on provability or on an external model theorem. It retains every physical configuration; it is not a compressed-history argument.

## Publication clarification

The reviewed Markdown note allows 'pair or length-prefix' and refers to old head-field conventions. Those choices are primitively recursively interconvertible and do not change the mathematical conclusion. For an exact release endpoint the final TeX should nevertheless select one literal encoding: duration header, head-field format, and eleven control bits. I sent this request to the author. The final assembled TeX is not yet part of this snapshot and needs an additive binding check when supplied.

## Reproduction

With Node24 in this directory:

```
node inputs/z-dense-loader-20261127/pool-semantic.mjs
node inputs/z-dense-loader-20261127/pool-independent.mjs
node rebuild-winner.mjs
```

The author source snapshots remain immutable; generated receipts are additions inside this review copy. INPUTS.json pins every copied input. The review inventory additionally binds this note, snapshotter, winner-only rebuilder and reproduced receipts.
