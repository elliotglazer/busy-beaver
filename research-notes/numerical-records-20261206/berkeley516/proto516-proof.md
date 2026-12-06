# A 516-state machine for ZF plus a limit club Berkeley cardinal

The [binary two-symbol table](machine.tm) has 516 working states, 1,032 transitions and one halting transition, from state 156 on symbol 1. Its SHA-256 is `83ab7ee43fb72eb77aceae0b70019e75d1544c12ac42609b6ae49c0ad14e5b26`. The following paper argument identifies its ordinary inconsistency target. This machine assumes no axiom of choice. Physical receipt

## One set parameter

There is an ordinal δ such that, for every U ⊆ δ, there is k with either k < δ, or k = δ and U has no greatest element. For every transitive set D containing k, there must then be an elementary j from D to D with critical point c < k satisfying

    For every i < c, if some v ∈ U exceeds i,
    some v ∈ U with i < v < c exists.

This is a closure condition under the operation that sends i to the least greater element of U whenever one exists. It holds automatically when U ⊆ c. When U is unbounded in δ it says that U ∩ c is unbounded in c. The order of the quantifiers matters: k may depend on U but must work for *every* D containing k. The formula represents elementarity by Chang's truth-set construction for infinite transitive D. It explicitly asks that j move c and fix every ordinal below c.

## Proof over ZF

Suppose δ is limit club Berkeley. If U is bounded in δ, choose a Berkeley cardinal k < δ above a bound on U. For every D containing k, the ordinary Berkeley property gives a critical point c below k and above that bound. Then U ⊆ c. If U is unbounded, it has no greatest member, so take k = δ. The limit points of U form a club in regular uncountable δ, and the club Berkeley property gives the required critical point. This also covers the empty U via the bounded case. [Definitions 3.8 and 3.9 of Bagaria, Koellner and Woodin](https://par.nsf.gov/servlets/purl/10149501#page=19)

Conversely, the empty ordinal cannot witness the sentence. At U empty the only possible k would be zero and the requested c < k could not exist. Fix η < δ and take the singleton U = {η}. Its greatest element forces k < δ. Test first on a large limit rank D containing k. Chang's elementarity lemma gives a genuine elementary map there. Its critical ordinal is nonzero and infinite and is an uncountable cardinal by the surjection argument for a rank, so k is infinite. Now every transitive D containing k is infinite, and the same elementarity lemma applies to all of them. A critical c in any such D cannot be zero. If 0 < c ≤ η, take i = 0 in the displayed condition. The only candidate v is η, which is at least c. This contradicts the condition. Hence η < c < k in every D containing k.

Thus k is η-proto-Berkeley. The least η-proto-Berkeley ordinal is an ordinary Berkeley cardinal by Theorem 3.4 and Remark 3.5(1) of Bagaria, Koellner and Woodin. It lies strictly above η and at most k, hence strictly below δ. This proves the Berkeley cardinals below δ are cofinal, even though the emitted formula never enumerates them. In particular δ is an uncountable limit ordinal. [Theorem 3.4 and Remark 3.5](https://par.nsf.gov/servlets/purl/10149501#page=14)

For unbounded U ⊆ δ the displayed condition makes U ∩ c unbounded in c. The k chosen by the machine may be below δ. Every transitive D containing δ contains that k as well, so the embedding conclusion applies to the original D. The choice k = δ also gives it directly. Thus the apex clause of the [539-state construction](accumulation-proof.md) holds. Taking U to be any club gives the club requirement. The singular-cardinal argument there, using a transitive set in which a continuous cofinal map is parameter-free definable, gives regularity. This proves the ordinary ZF equivalence.

The native search, its translation of a supplied halting trace to an ordinary refutation, and the target theory's internal completeness implication use the same arguments as for [559](choiceless-proof.md). At EXTRA the new fixed axiom and the two fixed ordinary proofs above replace their predecessors. Externally the machine halts exactly when ordinary ZF with a limit club Berkeley cardinal has a refutation. On paper EFA plus consistency of that theory excludes any proof in it of a numeral upper bound for BB(516). No independently kernel-checked theorem for this specific candidate or ordinary reverse proof compiler in EFA is claimed here.

## SAT experiment and physical checks

The SAT builder generates each group of decoder contexts whose permitted actions on both read symbols have nonempty common intersection. It enumerates such groups using intersections of the action signatures for the two symbols, discards contained groups, and asks whether at most k groups suffice. For the five nontrivial levels of this decoder, CaDiCaL 2.1.2 gave five satisfying covers and five unsatisfiable results at one fewer group. The respective minima were 2, 4, 11, 14 and 11 with the lower decoder layers frozen. These are solver results for those finite cover instances. They imply no global state-count minimum. The greedy allocator produced the same table bytes. The 23-state reduction from 539 came from the change of axiom. CNF instances and solver output · Solver results

Set `LCB_GUARD=nomax` and run `python build_sat.py --proto --ties` to rebuild. Run `python audit_539.py --516` for the second decoder check. The second run reproduced the exact table and verified all 61 ordinary donor runtime states and 5,120 five-cell decoder windows spanning 640 contexts. In 4,888 cases the physical excursion took one step, in four cases two steps, and in 228 cases three. The checker reads the saved physical arms without using the synthesizer's lists of valid states. Both passes use the same source instruction tree and register labels. Decoder replay
