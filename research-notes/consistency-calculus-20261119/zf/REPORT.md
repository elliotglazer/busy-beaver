# ZF track current status: two justified207-state alternatives

The latest conditional-top Shift experiments preserve AX/MP output at
the command level, but none gives a valid blank-start machine. The best
warm-runtime table has 209 states, passes 5,646 symbolic cases including
8,684 interior entries, and halts from blank after 44,767 steps. A revised
membership observer has seven source instructions but costs 218 states
after preserving arithmetic decoder behavior. It passes its complete
5,639-case runtime check and halts from blank after 42 steps. See
CONDITIONAL-SHIFT.md and conditional-shift-validation.json. The qualified
count remains 207. No process from that packet remains running.

The new push-return207 protocol preserves the AX gate and MP result in
the cache by replacing the old return with a shared Push block. It has a
verified finite blank start at95210 steps, gap60 and the original
counter2/zero-store scheduler boundary. Root independently reviewed its
source edit, complete tape, command compiler and fairness argument.
PUSH-RETURN-PROTOCOL.md records this alternative and exact evidence.

Fresh physical verification passes5668 cases with8716 interior calls.
Rebuilt decoder contexts number10999, including642 entrances during the
new boot. Targeted searches found no206-state table: five helper pairs
and4140 actions,4080 donor-row folds involving states17/125/129, and a
100-second recovery walk through179982 source graphs. The original walk
receipt remains preserved as1500 NUL bytes and receives no credit. The
distinct recovery receipt parses successfully and matches terminal output.
All processes in this packet finished.

FALLTHROUGH-BOOT-OBSTRUCTION.md also gives exact arbitrary-register
contracts for the rejected direct206 return deletion. Its failure is not
only the cold false alarm: AX discards the pointed-hull gate. A finite
boot into a core-justified store cannot repair that unchanged later
program into a ZF-consistency search. This is a stated restricted-family
obstruction, not an impossibility claim for all206-state machines.

## Earlier semantic MP simplification

The latest alternative removes the automatic zero pushed by successful MP.
It still has 207 reachable working states. Its exact single-row edit,
source semantics, paper proof-word translation, full symbolic primitive
check, and unchanged blank startup are documented in MP-NO-ZERO-PUSH.md
and mp-no-zero-push207-receipt.json. This is a valid research baseline at
the conventional proof level, not an achieved <=206 target or new kernel
certificate.

The new table passes all 5,619 source cases, including 8,640 interior
decoder calls, and reaches the exact old complete frame at step58,616.
An exact source-graph audit verifies the 19-instruction deletion. The
arbitrary-register suffix proof and 10,816 finite checks confirm that
successful MP now leaves the old stack intact. Root's separate proof-word
translation replaces the deleted zero with explicit proof padding.

Fresh bounded reduction attempts found no saving: 95,328 row-selection
folds, all130 helper pairs with107,642 helper actions, and192,094 source
rotation graphs. These checks used10,819 complete decoder contexts. No
process from this packet remains running.

A further destructive-MP experiment removes restoration of D after
copying it into T. It reduces the source to4,318 instructions but costs
208 literal states, because the old restoring copy remains shared by AX.
All207 existing entries and3,328 one-common-row helper actions fail to
avoid the new decoder state. The explicit208-state version passes its
5,614 full symbolic cases and exact old startup. See
MP-DESTRUCTIVE-TRANSFER.md. The smaller retained alternative remains207.

The earlier direct MP-return deletion did produce206 states but halts on
blank tape at44,441 steps. Its top-preserving CB1 repair has207 states and
passes valid-source physical checks, but halts from blank at43,227. Both
are rejected; see NF197-RETURN-EXPERIMENT.md. A direct NF197-backend
transplant also needs new adapters for source leaves fused into NF decoder
parents, a compatible implicit halt convention, and address restrictions.
No count has been claimed for that incomplete transplant.

The current internal equivalence target remains inside ZF, as described
below and in ZF-INTERNAL-EQUIVALENCE.md. The following sections preserve
earlier findings and distinguish historical PA-base requirements.

## Earlier relaxed-base and full-runtime packet

The current authorized base is ZF itself. A conventional proof of ZF |- Con(C) iff ordinary Con(ZF) is written in ZF-INTERNAL-EQUIVALENCE.md. No Lean build was run. The physical target remains at most206 working states; the verified baseline remains207.

This packet emitted two206-state candidates and rejected both. The13-to-37 fold passed canonical source decoding but failed blank initialization. The102-to-55 fold also passed all4,341 canonical decoder frames and exact58,616-step blank startup, but failed the full increment primitive at source site43 because the runtime revisits the decoder with modified path bits. Neither table is an accepted machine.

A full symbolic replay of the unmodified207-state baseline passes all5,644 primitive/branch cases, with arbitrary natural gap and arbitrary valid register file represented by symbolic segments and the pinned register-box rules. It observes8,678 interior decoder entrances. These yield6,067 distinct partial fixed tape prefixes, each checked to exit the decoder before reading any unspecified cell. Adding them to the4,797 canonical/startup frames gives10,864 complete decoder-context cases. A120-second search tested114,124 contextual row-selection folds and found no candidate that passed this stronger family. This is a bounded negative experiment, not an impossibility result.

Reproduce with Python -B full_runtime_baseline.py, then Python -B complete_fold.py. The latter uses the recorded complete interior-entry artifact; complete_contexts.py verifies that each extracted partial prefix covers every decoder read. The two rejected tables are retained for audit, with rejection details in REJECTED-206-CANDIDATES.md. Current pins and artifacts are in packet206-receipt.json.

The earlier PA-base notes below are historical and are superseded for the current requested goal by the ZF-base note.

---

# ZF track: first NF192-inspired experiment

The measured literal result is **207 states, unchanged**. No 206-state candidate was produced. A concrete variable-free translation of the pointed-hull schema was implemented and checked, but its proof calculus and literal compiler are not complete. The starting ZF207 package also does not supply the requested PA-internal equivalence with ordinary Con(ZF) as an explicit endpoint.

## Fixed target and starting evidence

The target remains PA |- Halts(M) <-> not Con(ZF), with ordinary classical first-order ZF including full Separation and Replacement, and with a fixed conventional arithmetic coding. A stronger metatheory, a different consistency predicate, or independence alone does not meet this target.

Pinned public baseline: jamesyc/BusyBeaver commit 8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0, ZF207/data/zf207.tm. SHA256 e8bbb3d03034a24b27d1255533910581e981b1cdda63e11696ee06b02a18e9b2. It has 207 working states and 414 transitions, start state0 and halt207.

The paper's explicit internal statement is PA |- not H_phys -> Con(T), where T is an auxiliary arithmetic theory with Craig-style axioms extracted from the numeric calculus C. The README advertises ZF independence under consistency/soundness assumptions. Machine207Refutation.lean explicitly distinguishes its literal-halting iff C-refutation theorem from an identification with ZF inconsistency. Thus neither an unchanged machine nor an exact decoder reduction automatically establishes the user's stronger ordinary internal equivalence. This is a baseline proof obligation, not a demonstrated error in the published independence result.

## Concrete variable-free translation

The implemented source is the actual semantic pointed-hull condition from the paper, universally closed over u0,v0:

exists C. (R(u0,v0) -> v0 in C) and
  forall z in C. ((exists p. R(p,z)) and
    forall u subset z. ((exists v. R(u,v)) -> exists w in C. R(u,w))).

Here R is a schema placeholder for a definable relation, with fixed parameters. It is not a second-order quantifier over arbitrary relations. A complete implementation must also compile arbitrary defining formulas and their parameters; this experiment does not silently replace that obligation by an oracle for R.

An environment is a nested ordered pair of assigned objects. Fst and Snd are the usual pair-projection relations. The projection for variable index i is Snd^i ; Fst. Each formula is translated to a diagonal relation on environments. Relation terms contain no individual variables or quantifier constructors.

The conventions are composition left-to-right, converse A^op, and identity relation I. Put Test(A)=I intersect A and Not(P)=I intersect complement(P). For projections pi,pj:

- x_i in x_j translates to Test(pi ; E ; pj^op).
- x_i=x_j translates to Test(pi ; pj^op).
- An R atom uses R in place of E.
- Conjunction is intersection; disjunction is union; implication is Not(P) union Q.
- exists x. P translates to Snd^op ; P ; Snd.
- forall x. P translates to Not(Snd^op ; Not(P) ; Snd).

Intersection is expanded into complement and union. The resulting primitive operations are union, complement, converse and composition, with constants I,E,R,Fst,Snd.

The semantic correctness proof is an induction on formulas. Atomic correctness follows from functional projections. Boolean operations preserve diagonality and implement their truth tables on diagonal pairs. For an existential, an environment e is related to itself exactly when some pair <a,e> belongs to the body's diagonal relation. Snd is functional, so no off-diagonal pair is introduced. Universal correctness follows by complement relative to I. Lexical environments ensure bound-variable shadowing is handled by the newest projection. For a closed formula the truth value is independent of the initial environment, so validity corresponds to the translated relation being I.

This establishes a semantic translation into actual relations. It does NOT establish completeness of any proposed small equational axiom basis, and hence is not yet a conventional proof of PA-internal equivalence for a new proof-search calculus. An abstract algebraic presentation must exclude spurious models or carry an appropriate interpretation/completeness theorem. Simply using ordinary relation-algebra laws without checking that theorem is not an accepted shortcut.

### Measured translation cost

pointfree_hull.py produced these exact syntax counts:

| Representation | Tree nodes | Distinct DAG nodes |
|---|---:|---:|
| Original formula AST, R treated as an atom | 26 | not used |
| Expanded relation term | 279 | 138 |
| After elementary Boolean/relation identities | 241 | 103 |

The normalization uses complement/converse involution, identity laws for composition, union idempotence and union commutativity. All are valid in every actual relation model. There are 96 independent finite checks comparing ordinary first-order evaluation with explicit relation-set evaluation, plus 96 checks of full relation equality before/after normalization. The models are finite value/environment test structures, not models of ZF. Tests detect binding, composition-direction and Boolean mistakes; the induction argument above supplies the general semantic reasoning.

None of these syntax counts is a machine-state count, source instruction count, or evidence that a 206-state realization is impossible. The expansion does show that elimination of variable symbols is not automatically a cheaper emitter. Additional operations and their axioms must be priced before claiming savings.

## Literal-table experiments

1. **Ordinary output-labelled bisimulation.** Partition refinement preserves the write bit, move direction and successor equivalence classes for both tape symbols, with halt distinguished. All 207 states remain distinct and reachable in the transition graph. No reduction.

2. **Universally valid local macro contraction.** For every state/read row and odd path lengths3 through31, symbolic execution branches over both values of every newly read tape cell. A contraction is admitted only if every branch has the same legal one-step summary, all noninitial tape cells are restored, and no intermediate halt occurs. Branches are capped at512; capped cases are inconclusive. No row contraction was found. The first run through depth9 also found none. This search proves no impossibility beyond its bounded candidate class.

3. **Decoder-context row sharing.** Reused the public ZF209-to-ZF207 decoder boundary construction, with the exact209 and207 tables. The decoder has one outside entrance with a known left marker. All10,693 symbolic reference cases were generated; the207 machine reaches the exact reference exit, head and tape in every case, with at most54 steps. Every decoder state reads both symbols somewhere in this case family. There are no pairs compatible for merging solely by dropping unused read rows. No proposed merge passes the prefilter, so no206-state table is emitted.

The macro search emitted contracted.tm with207 states. It is the original machine under harmless deterministic state renumbering; it is not a new candidate record. The decoder comparison independently reproduces the finite boundary evidence for207, not the full published formalization.

## Reproduction

Use the installed Python executable C:/Users/glaze/AppData/Local/Python/bin/python.exe, with -B to avoid writing dependency caches. From this zf directory:

```text
python -B macro_minimize.py --table baseline/data/zf207.tm --out . --max-depth 31
python -B decoder_fold.py
python -B pointfree_hull.py
```

All previous project files were read-only. No Lean/Lake, certificate replay, remote compute, unbounded machine run, or publication occurred.

## Remaining acceptance work

Before a point-free literal candidate can meet the request, supply a complete finite/schema equational proof calculus; uniform translations of arbitrary formulas including parameters and all ZF schema instances; PA-provably total refutation maps in both directions; an actual axiom-emitter register program; and literal-machine startup and unbounded simulation arguments. The existing207 endpoint's auxiliary-T calibration must not be relabelled ordinary Con(ZF).

The immediate useful next step is to settle the exact internal proof translation, then price an emitter for the concrete relation terms. An uncalibrated smaller table would not answer the user's request.
