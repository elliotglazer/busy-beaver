# Logical audit of the predecessor

AI review, 6 December 2026 UTC. **Accept the logical implication and converse.** I give a short reverse interpretation below. It preserves the shared witness for B, P and copy without a new translation all the way back to CGB2. With the separate physical simulation in both required directions, this suffices for the ordinary numerical claim under syntactic consistency of the comparison theory. This is a written review. I inspected the sources and existing build record, did no build, and did not verify the physical simulation.

## Pin and command boundary

I checked `target.txt` (SHA256 `3c047b3f6ac74b1ded7254247102256d3121a318dac59a5a1808b00b580c0773` with newline) against both literal forms in `CWord.lean`. Relative to the 188-symbol word in the initial `ZF/machine/proof`, this replaces [34,39) and [180,185) by P++, giving 184 symbols. I symbolically parsed the new word with the initial `formula.py` and checked the two changed subtrees, equality of the other parts and both guards. The letter P pushes numerical 0. Each + increments the top code, so the result here is 2 even though a + elsewhere may change a connective tag. The formula named P in `CRaw.lean` is unrelated to this letter. The constants used in the two negations are now literally 2, while the proof sought still ends in 1.

The `b1.log` overlay (SHA256 `c658f7dc4bd90fb9265d65c6adb28200fc4375c36bae8efb3c152666d3b5cb08`) reports `word`, `spelling`, `ofZF`, `commandsOfZF` and `Spruce.fromZF` with at most propext, Classical.choice and Quot.sound. The local imports precede the old Chime/Spruce paths. The listed order rebuilds the affected dependencies. The inherited command and clock imports below CCold and SCold are generic in the schemes. The unused simp arguments in CAudit are harmless. The “187-token” comment in CWorld is stale.

Use **Spruce** for the biased scheduler. Its decoder and equality branches differ from the plain command implementation. `Spruce.spruce_command` connects the biased cold stop directly to `Proof raw 1`. The two clocks have equivalent stopping assertions. Their individual steps need not agree. In particular the all-valid memory invariant cannot be asserted at cold entry since T contains 2. The ten explicit `Spruce.flush` transitions require only lower bounds on the zero-parameter A16 and A7 and reach the clean state with proof slots zero. Arbitrary later inputs satisfy soundness from this state, independent of the compiler’s stricter Fits conditions. Completeness uses the forcing and clock bound, not a claim that every payload occurs.

## New frame argument

With a=0 in A16, `CMarker.explode` gives 2 → p for every p because the consequent of the inner negation no longer depends on p. The diagonal incidence is false **by definition** in the abstract frame. No axiom asserts every raw M(i,i) false. This distinction matters at repeated indices. For d=h the raw witness still refutes E at the copy and the abstract comparison is reflexive. The membership atoms used to read B and P are off diagonal by the two guards.

The key possible circularity is a copy or self-stability claim before a usable mark is available. I found none.

* `CAudit.activeRaw` uses VM at the other end of a symmetric step. It preserves the moving formula jointly with a disjoint positive incidence. `nocopyFail` uses precisely this result with high padding, so only marked copy follows.
* `CSplit.seeds` obtains the first mark from B on a reverse step using an everywhere false label, before requesting a copy. Thus the marked part is nonempty in every nonempty canonical frame.
* In `CF.popSelf` the two copies start after reaching m(a,b). The return along b,a may reach a different world. It still satisfies the alleged failure and now carries a transferred mark disjoint from i, contradicting active movement.
* `protectedWitness` chooses a,b before c. A hypothetical true c at the intermediate world itself implies Pop there, so the reverse step rules it out without assuming a mark there. B then gives a mark m(x,c) elsewhere. This mark implies Pop by the choice of a,b, recovers the guarded facts and lets activity restore the original mark at the intermediate world. This suffices for local box elimination and bilateral transfer. In the final restoration the original mark is already available, so the fresh label is the ordinary negated slice.
* `CTags` separates the permanent labels from both marker endpoints and the third marker label. `CEmbed.translated` preserves the marker at generalization. The CGB2 conclusion 1 translates to abstract false. The canonical extension and box lemmas therefore force a Pop proof of 1 from CGB2 inconsistency.

## Short reverse proof into the initial verified 161 calculus

Use the original **Chime** rules of the initial `ZF/machine/proof/lean/JCProofArith.lean` in the readable orientation over the natural numbers. Define t on the entire Pop code space by

    t(0)=0,   t(1)=1,   t(2)=M_old(2,2),   t(3)=3
    t(A_pop(x,y))=A_old(t(x),t(y))    for A in I, Q, M, E.

Use the named constructors on each side, including translation of the binder index. With C(i,j)=tri(i+j)+j, the source orders the pair as (y,x) for I,M,E and (x,y) for Q. The target reverses these orders. Both use tags 4 through 7 plus four times the pair. Every code ≥4 has exactly one such decomposition into smaller codes.

No output of t is bare 2. Consequently the special image M_old(2,2) cannot equal the translation of any compound, since that would require two outputs equal to 2. The distinct tags and induction on the larger input prove injectivity. This preserves both guards. The order condition on A7 need not survive. Use the target’s `NightPA.fullA7` in `NPARules.lean`.

Write B for M_old(2,2) and D for M_old(t(d),t(d)). In the target `Mid.explode NightPA.newRules` from `MBasic.lean` proves both B → D and D → B. Under t, the A16 left premise L, the formula R = Q at t(d) of t(a), and the whole G antecedent K coincide literally with those in the old instances at the translated parameters. The only differences are outside all boxes.

* A16 gives L → ((R → D) → t(h)). Compose R → B with B → D under the two hypotheses and discharge them by the inherited implicational combinators. This gives L → ((R → B) → t(h)).
* G gives K → D. Compose with D → B to get K → B.

MP, GEN and the 0 axiom are immediate. Induction using the old certificate closure rules therefore turns any Pop proof of 1 into `J168.CProofA (PAM ℕ) 1`. This includes all numerical parameters, repeated indices, and formulas that themselves contain the atom 2. There is no need to infer substitution of equivalent indices or to change a binder by propositional equivalence.

Take `NightPA.proofToZF` in `NPAZF.lean` at ℕ and standard adequacy to obtain O’Rear inconsistency. Equivalently, pass via `Chime161.ordinary` in `JNight.lean` and `Chime161.exact_result` in `Proof161.lean`, or directly to ordinary ND by `Joint161.linked` after that old machine step. This is an external use of the 161 comparison. The Night write-up alone has a different placement of the copy requirement, so importing only its witness argument verbatim would need additional justification.

## What the numerical conclusion requires

Use ordinary first-order ZF with Foundation, its conventional Hilbert presentation T and the classical ZFC metatheory of [the joint comparison](../../ZF/ordinary/PROOF.md) with [the second detailed review](../../ZF/ordinary/review/REPORT.md). The Pop overlay’s `proof/src/Cryptids/Propositions.lean` and the initial review copy agree byte for byte. In particular the O’Rear endpoint is unchanged.

**Externally**, a halt yields a Pop proof by command soundness and hence an ordinary natural deduction (ND) refutation by the reverse argument. If T were consistent, ordinary countable completeness gives a set model of its closed rows and ND soundness excludes that refutation. Thus under Con(T) there is no actual halt. Avoid the separate Lean theorem `never`, which uses a surrounding universe model. No such extra consistency argument is needed.

**Inside T**, use the comparison’s I → F → N unchanged. Here I asserts a T refutation, F a five-row ND refutation with empty local context, and N an O’Rear proof of code 1. The Henkin construction and the regular inner domain of a five-row model handle the Foundation mismatch. Ordinary soundness on that set model suffices. The finite ND compiler then gives an O’Rear proof of the specified open atom. Simply identifying that predicate with ordinary inconsistency by its name would skip essential work.

Continue directly from N. `ZFToCGB2Final` instantiates the finite syntactic interpretation via bisimulation and interpreted membership. It translates proof steps and the axiom templates into ND, generalizes open self-membership, contradicts the empty witness, then compiles to CGB2. `CGB2Iso` swaps the argument order recursively, with unrestricted A7 derived first. These constructions, their freshness checks and the finite-proof inductions operate on T’s own ω. Then replay the Pop frame and command arguments there. The theorem set is defined by finite certificate existence. Local deduction from any subset of ω uses only finite MP trees with theorem or assumption leaves. In `CWorld.seq` the next extension is determined by a derivability test, a classical definable case split. Worlds form a subset of the power set of ω, and evaluation of the auxiliary finite modal syntax over this set is defined by recursion. Induction on the translated derivations over T’s own proof codes is therefore available with set parameters. Neither simultaneous witness selection nor a truth predicate for T is required. Compilation of a proof and the clock barrier are finite-list and natural-number inductions. Together with the command-to-literal simulation in T this proves there that I implies blank halting.

The Lean natural-number arrow alone does not prove this last internal implication. The written internal argument supplies it. Neither an extracted PA derivation nor a new formal arithmetic calibration is required. An external equivalence of the two standard existence assertions alone would be insufficient.

For each fixed standard time bound, T verifies the particular finite nonhalting prefix. A numeral upper-bound proof specializing to the reviewed table would thus prove its divergence and then Con(T), contrary to Gödel II. Padding gives the same result for larger counts. This excludes a proof of the true numeral equality under ordinary consistency. It does not by itself exclude a proof of the positive halting assertion or a refutation of that equality.
