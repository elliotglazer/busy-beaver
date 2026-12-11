# From a literal table to a numerical obstruction

This is a guide to the included proofs and a written derivation of their Busy Beaver consequence. The claim concerns ordinary time on blank binary machines. It uses no output counter or special signal.

## What Lean proves

In [Proof161.lean](lean/Proof161.lean), with namespace Chime161, the statements are

    machine : Machine 161 2
    shape : machine.bundle.states = 161
    internal (M : Type) [PAStructure M] [PAModel M] :
        mHalts M machine ↔ MZFInconsistent M
    calibrated : PAProvable ((paHalts machine).iff paZFInconsistent)
    exact_result : ConjectureMachines.Halts machine ↔ ZFInconsistent
    never : ¬ ConjectureMachines.Halts machine

The first line gives the type of a definition. Shape is reflexivity. The other four proofs report only propext, Classical.choice and Quot.sound. The independent comparator statement contains shape, exact_result, calibrated and never. The model-by-model statement internal is also proved directly.

The important order of dependence is from arbitrary PA models to PA provability, then through adequacy in the natural numbers to exact_result. The separate never theorem invokes [soundness in Mathlib's ZFSet](lean/Cryptids/Semantics/Zf/Soundness.lean) in the surrounding Lean foundation. That consistency argument is unnecessary for calibrated. In particular this use of a surrounding model does not give PA or ZF a proof of its own consistency.

## Step 1. From bits to registers

[Cryptids/Machines.lean](lean/Cryptids/Machines.lean) defines step by reading, writing and moving, init on a blank tape, and Halts by termination of the partial evaluation. [JMachineDef](lean/JMachineDef.lean) reads table.tm into a decision tree. [JShape](lean/JShape.lean) independently lists all rows and proves compatibility. [JBootloader](lean/JBootloader.lean) computes the prefix in blocks. [JLiteral](lean/JLiteral.lean) checks the only missing action, absence of early halt, initial register vector and address. The exact configuration is given in README.md (`README.md`).

Number the 48 control cells from 0 at coordinate −47 to 47 at coordinate 0. The head at dispatch reads cell 39. Cells 39 down to 0 contain the complement of an address padded on the right with zeros to length 40. Cells 40 through 47 contain 01111110. To the left of cell 0 are padding ones, a 00 gate, then each register r as r+1 ones terminated by zero. The order is PL, Y, T, W, A, D, NP, H, S. The first values are (4,0,2,6,0,0,0,0,0), with pad 11.

For a fixed window the control either stops, returns directly to dispatch, or reaches the unary machinery on the left. The last case has a known addition or subtraction selector. In the finite check the successful return starts at cell 1 in state 27 and the zero return in state 28. Both successors of each subtraction are checked. Every bit of the resulting window must agree with the destination. The complete list has 1,391 additions, 1,092 conditional subtractions, 12 jumps and one stop.

The unbounded part uses the two gate zeros and the separating zeros to count off a register. Each run has a mandatory one. A successful subtraction removes a one, addition extends a run, and the return moves the intervening file and gate to leave one more padding one. On zero the subtraction returns without changing the file or pad. The induction on the intervening rightward string uses blocks 1 and 01. The scan encounters 00 at its end. For example the pending-zero return transforms 0 S 00 into S 00 1 by handling one such block at a time. The finite gate and branch checks are joined to these uniform lemmas in [JRegisterProtocol](lean/JRegisterProtocol.lean), [JVMCorrectnessBase](lean/JVMCorrectnessBase.lean), the eight JVMCorrectnessPart files and [JVMCorrectness](lean/JVMCorrectness.lean). The unary proofs are in [RegisterProtocol](lean/third_party/jamesyc_busybeaver/ZfThirdParty/RegisterProtocol.lean).

[JRelation](lean/JRelation.lean) and [JGhostSim](lean/JGhostSim.lean) check a correspondence in both directions between 2,496 physical and 2,494 logical sites. The distinction permits control states at which certain registers are known. [JArithVM](lean/JArithVM.lean) and [JArithVMSoundness](lean/JArithVMSoundness.lean) connect coded finite runs in PA models. The proofs supply progress and both directions of halting transfer. Agreement on examples alone would not exclude a divergent internal routine or a premature stop.

## Step 2. A smaller proof search

The [command definitions](lean/JCProofArith.lean) use Cantor pairing, a three-command decoder and two orientations for the syntax. The readable orientation has implication I, quantification Q, negative incidence M and a comparison atom E. Arithmetic tags are respectively 4, 5, 6 and 7 added to four times a pair, with Q pairing body before index. The physical stack uses the swapped constructors. Arithmetic offsets allow generating the ordered implicational schema with parameter u ≤ d. See fullA7 in [NPARules](lean/NPARules.lean) for release of this restriction.

One compression is to combine two transports, a stability condition and a witness in one formula G. The following displays the readable orientation of cAxGA. Arrows associate to the right.

    J   = M(a,d) → M(a,h)
    X   = M(d,a) → M(h,a)
    e   = E(h,d)
    A34 = (J → X → e) → e
    VM  = (a → M(d,h)) → Q_a (a → M(d,h))
    B   = Q_d ((Q_d ((M(d,a) → a) → a)) → a)
    Y   = Q_h ((Q_h ((Q_a J) → B)) → a)
    P   = Q_d (Y → M(d,a))
    G   = (A34 → VM → Q_a Q_d (P → B → e)) → M(d,d)

The guard requires a ≠ d and a ≠ h. The case d=h is allowed. The two occurrences of e in A34 and the shared d-binder on the core are significant. Where e is false, A34 gives both J and X by classical implication. Where e holds, it requires neither. P and B must be obtained at the same witness. formula.py (`formula.py`) spells out the 188 symbols (`target.txt`), the two parameter updates and the side conditions. This check concerns the expression. The exact register implementation, including the two comparison exits, is verified by [JCEnumSimArith](lean/JCEnumSimArith.lean) and [JCEnumSoundnessArith](lean/JCEnumSoundnessArith.lean).

There are two completeness traps. First, the initial command store is not empty. [TickStartup](lean/TickStartup.lean) supplies the ten command transitions and no-earlier-halt proof connecting it with the intended initial search. Second, a zero program pointer starts a forced SHIFT with the current candidate as its tail. Positive pointers decode their predecessor and advance the counter. The candidate therefore need not go up by one between fresh starts. Completeness cannot be inferred by saying that every word will eventually be tried in increasing order.

The proof compiles an internal refutation into a tail which forces halting from every admissible incoming memory. Assuming no halt, the relation describing reachable counter and pointer pairs obeys the clock rules of [TickClock](lean/TickClock.lean). Pairing on diagonals gives B(t+j) = pair(t,j) + 1 + j for B(t) = pair(t,0) + 1 in the clock convention. [TickCover](lean/TickCover.lean) uses bounds for returning to zero and explicitly coded SHIFT, MP and AX predecessors to rule out skipped targets. Its clockHits gives a reachable pair at the required pointer. [TickComplete](lean/TickComplete.lean) contradicts nonhalting. In reverse, [NightCmd](lean/NightCmd.lean) and the arithmetic soundness proofs preserve the coded proof invariant through the run. A stop supplies the certificate of code 1. [JNight](lean/JNight.lean) concludes, for each PA model, that mHalts is equivalent to J168.CInconsistentA. The old module names are retained for source compatibility.

## Step 3. The logical comparison

Both directions are needed for the formal equivalence. The direction from an internal ZF contradiction to halting is essential for incompleteness. An external equivalence true only of standard integers would be insufficient.

* [MForward](lean/MForward.lean) obtains a proof of code 1 in the reference calculus from MZFInconsistent via the Cryptids Link4 theorem. [MWorld](lean/MWorld.lean) and [MCan](lean/MCan.lean) form an external canonical frame over an arbitrary PA model, with internal Chime proof certificates as theorem axioms. Local deduction uses finitely many external MP steps. The box truth lemma, symmetry and high indices allow fresh coded tests. [MRaw](lean/MRaw.lean) extracts the two transports and simultaneous witness. [MBi](lean/MBi.lean), [MVac](lean/MVac.lean), [MStart](lean/MStart.lean) and [MHRestore](lean/MHRestore.lean) justify two-sided transfer, vacuous binding, existence of a marked point and recovery of the required witness. [MFields](lean/MFields.lean) states these obligations precisely. [MEmbed](lean/MEmbed.lean) verifies the old rules on the marked region. A translated proof of 1 would be false at the available marked point unless Chime already proves 1.
* For the converse, the tagged translation in [NPAHull](lean/NPAHull.lean) interprets the new rules in the old system. [NPATransports](lean/NPATransports.lean) proves transA34 with its actual implication orientation. Repeated indices and the additional binder require their own translation and vacuity arguments. [SPATransfer](lean/SPATransfer.lean) supplies recoding between presentations. [NPAZF](lean/NPAZF.lean) carries the resulting proof of 1 back through Link4.
* The frame is a metatheoretic object. In particular [MEmbed.translated](lean/MEmbed.lean) uses induction on the internal proof with an arithmetically expressible translated provability predicate. It does not use external induction over a nonstandard number of lines or a truth predicate for arbitrary ZF formulas. [MFinal](lean/MFinal.lean) discharges the abstract fields and [MConnect](lean/MConnect.lean) combines both implications. [NPABridge](lean/NPABridge.lean) uses first-order PA completeness. [Proof161](lean/Proof161.lean) then gives calibrated for the literal machine.

## The numerical deduction

Fix a conventional recursively axiomatized presentation T of ZF with its standard arithmetical proof predicate. Write H for the represented blank halting assertion and C for paZFInconsistent. The formal target [ZFInconsistent](lean/Cryptids/Propositions.lean) is Stefan O'Rear’s Hilbert predicate ZFProvable applied to zfMem 0 0, the formula v₀ ∈ v₀. The separate Wade predicate in that source is not the target.

The written comparison assumes the following identifications, as in the cited machine lineage.

1. T interprets PA on its natural numbers. It verifies the arithmetic representations of machine computations and of the ordinary BB time bound. A proof of a fixed bound specializes to this particular 161-state table. The finite table, cardinality and start are explicit.
2. Use the O'Rear coding as a faithful proof presentation of T, or supply the proof translations for the chosen presentation. In particular a standard certificate for C must yield an actual T-contradiction, and T must prove that an internal T-proof of contradiction gives C. For equivalent proof codings these follow from the elementary syntactic proof transformations. Explosion gives the indicated self-membership formula from contradiction. Its negation follows by Foundation in ordinary ZF, so proof of the formula gives contradiction. Self-membership is used as a contradiction code, with the free variable convention of the Hilbert system. The comparison of alternative presentations is an external hypothesis here.
3. The ordinary proof predicate for T satisfies the Hilbert–Bernays–Löb derivability conditions, so Gödel II applies to the resulting standard consistency sentence.

Assume T is consistent. By the standard equivalence and item 2 the machine has no actual halting run. By calibrated and item 1, T proves C → H. Thus a T-proof of ¬H would give a T-proof of ¬C and then of Con(T) by item 2. Gödel II excludes that proof.

Now fix any standard b. A proof of BB(161) ≤ b would give, within T, that H implies a halt within the proposed time limit. The actual prefix through b+1 is a specified finite calculation with no halt. Its verification uses only finitely many elementary arithmetic facts, so T proves that bounded nonhalting fact. Using b+1 accommodates either convention for counting the missing action. Together the two proofs give ¬H, a contradiction. This is a separate metatheoretic argument for each standard numeral. It does not exclude a proof that some finite bound exists.

Consequently even the true numeral equality is unprovable. Inert padding gives the same conclusion at larger counts if unreachable rows are permitted. If T is also arithmetically Σ₁-sound it cannot prove the false existential halting statement H. Under that stronger assumption T cannot refute the true numerical equality either. An actual maximizing run proves the corresponding lower bound in T, and a strictly larger running time would have a finite existential witness. The pointwise upper-bound exclusion itself needs only consistency with the identifications above.
