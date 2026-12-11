# A blank binary 132-state proposal for pure New Foundations

## Statement and scope

Work externally in classical ZFC and assume syntactic Con(NF). Pure NF has extensionality and stratified comprehension, without urelements or an added counting axiom. Interpret PA on all finite Frege cardinals, with the usual coding of tables, finite runs and proofs. For fixed standard n and M, write U(n,M) for the assertion that every halting run of an n-working-state blank binary machine lasts at most M moves. The proposal is

    for every standard n ≥ 132 and every standard M, NF does not prove U(n,M).

This also excludes a proof of an exact numeral value. The quantification over numerals is external. The claim leaves open an existential bound inside NF and the smallest n with this property. Excluding an NF proof of the false existential halting assertion by the soundness argument would additionally require arithmetic Σ₁ soundness.

## The table and its interface

The SHA-256 of machine.tm is
`cf49ff23ec42526ffe76bb779047ddd160eb9d2e1b48f455630613cfe8a8fe2d`.
The only terminal action is `44 0 0 L 132`. All labels are reachable in the transition graph. Graph reachability makes no assertion about which actions occur on the blank run.

Starting in state 0 at 0 on the blank integer tape, after 431118 moves the head is at −10 in state 127. The complete support is specified by the following three pieces, with zero everywhere else.

* Cells −49 through −10 hold the complemented 40-bit expansion of 598, most significant bit first.
* Cells −9 through 3 hold 1000101011001.
* From −50 going left there are 443 ones, two zeros and seven blocks of the form 1^(v+1) 0. The values in order O,T,R,B,C,L,S are 0,0,9,0,30,0,49.

The checker translates the origin so −49 becomes offset 0. This is the cap of the 50-cell control window. It starts the arithmetic simulation at instruction 2011 after the zero push of the header. The W block is absent.

### The unbounded register file

Number slots from zero in order O,T,R,B,C,L,S,W. At offset −1 state 8+j increments slot j and 17+j tests and decrements it. The left scans cross the padding, the two zeros and j blocks, reaching 47 or 3. A success returns at offset 0 in 25 with one more padding one. A zero test that fails returns there in 26 with padding unchanged. The cap must be one at issue.

Here are the induction details for the ten local rewrites in verify.py, function engine. Read words in physical left-to-right order. State 5 has a zero immediately behind it. Its three rewrites carry that marker across a one, a separator with a compulsory one, and finally the gate with cap one. Induct on run lengths and the number of intervening blocks. The last rewrite on 0001 takes four moves. State 6 crosses the same blocks without a change by its one scan and its 01 and 00 rewrites. State 3 starts the unchanged return on 01 and the marker return on 11. This proves both decrement outcomes.

For increment, 47 crosses the selected ones and replaces the separator by one. Let D be the more distant blocks in physical order, each a zero followed by a positive run of ones. Starting in 2 just left of the final one, the transformation 00 D 1 → D 010 ends in 5 just past the result. The two initial blanks are available outside the file. For empty D use the 001 rewrite of 2. For D ending in 0 followed by v+1 ones, use the 11 rewrite of 2, v one scans of 47 and its zero rewrite. This leaves 00 D' 1 followed by v ones and 01, where D' omits the last block. Apply induction to the prefix and carry the marker across the remaining ones and 01. This restores the outer blocks and supplies the selected block with its separator and extra one. Carry the marker through the old ones and the intervening blocks. The right scans in 25 and 26 finish the returns. This proof covers arbitrary finite lengths.

For the first W test there are only seven blocks. The following additional local identities were checked in the separate physical replay. Each side gives state, zero-based head index and word. They can also be read directly from machine.tm.

    3  0 001  → 25 2 010   in 4 moves
    25 0 01   → 25 2 01    in 2 moves
    25 0 001  → 25 3 001   in 9 moves

State 3 finds a blank beyond the S separator. The first rewrite creates W=0 and reduces S by one. Positive S guarantees a remaining compulsory one. The next two rewrites and the one scan carry 25 across the blocks and the gate with its first padding one. Padding began positive and has never decreased. This is the successful continuation of a virtual W=1 test on the reduced stack. Positivity at this particular test is proved below. The 768 ordinary examples, 600 positive installation examples and one invalid zero control supplement the induction.

### Both continuation paths

The checker reconstructs the graph G of register instructions. A set of possibly positive slots starts at {R,C,S}. Take unions at instruction joins. An increment includes its slot, a failed decrement removes it, and a successful decrement keeps the incoming set and is considered whenever its slot may be positive. Always consider failure. These operations overapproximate the true support by induction.

Starting at the blank cut, follow literal window moves up to each selector or halt. For each issued instruction and entire issued word, enqueue the possible returns in 25 and 26 with the corresponding postconditions. Check the path into a repeated issue before merging. A request inserted before the intended operation must be a decrement of a slot proved zero by the incoming postcondition. Continue from 26 on its actual updated word. Only at the intended issue may one weaken to the union at that instruction. No inserted test uses W. At instruction 8 the union permits the first W success. The sole halt must correspond to arithmetic instruction 1976.

The finite closure has 1517 distinct nonterminal instructions and one issued word for each. From 25 there are 1517 scans, from 26 there are 714, and the initial scan completes 2232 phases. There are 2255 selector exits, including 16 forced failures on O, six on L and two on C. The C failures occur on 1984 → 1986 and 4000 → 1946. At 1986 a different incoming edge can have C positive. Losing the predecessor condition too early would invalidate the first justification. The longest phase uses 333 window moves, excluding register work. All window reads stay within offsets 0 through 49. Together with the file proof, this gives finite positive duration, the correct branch and an unchanged window across each file operation. The mutation tests measure sensitivity only.

## Arithmetic change and launch

Use P(x,y)=(x+y)(x+y+1)/2+y, I(x,y)=2P(y,x), E(x,y)=I(x,y)+1 and header H(x)=E(0,x). Pack a list by nesting P to the right. The six postfix words in verify.py use A,B,C,Z for rank, parameter, cache and zero, star for I and plus for successor. Generate from zero, the six rows with cache positive and the last row restricted to positive rank, and detachment from E(x,y) and x to y. Write F for a finite derivation of 2.

Compared with the earlier arithmetic graph, the C increment at 1947 is replaced by T increments at 1947 and 4000 returning to 1946. The extra instruction needs no additional binary label. This permits two register restorations to share control. The finite closure checks all uses of this sharing. The earlier comparison proof must be replaced as follows.

At 1909 write t for top, h for cache and v for parameter including the immediate. Pushing B and applying star restores the stack and makes T=n=I(t,v). Instruction 1944 tests C before T.

* If h ≤ n, h successful pairs leave C zero. After j successful B tests at 1946 the triple (B,C,T) is (v−j,0,n−h+2j). At exhaustion, 1948 drains n−h+2v units of T. Each success returns through failed C and B tests. The final failures at 1948, 1951 and 1949 reach 1971 with T,B,C zero.
* If h > n, the first T failure leaves C=h−n−1. Transfer B to T. Failure at 1949 gives exactly h=n+1 and T=v. Success there retries through 29 at rank zero, with C=h−n−2 and B=0. The comparison-entry cache strictly decreases. Every retry has parameter zero, so after any retry the eventual top is zero.

Thus the comparison returns v on a match h=E(t,v) and zero otherwise. Both outcomes give zero when v=0. It clears B,C and scratch, preserving S and W. It observes zero and then pops once. The observation at 1971 accepts exactly C=2. Intermediate comparison values are invisible.

At the blank cut the suffix gives H(30)=931 and ten blocks of six rows at ranks 9 down to 0, caches 31 through 40 and parameter zero. The final rank-zero row is discarded by the automatic comparison, which misses because its putative matching implication exceeds the cache. The preceding row becomes the cache. The 58 earlier values in reverse order and the header lie above tail 49. Direct evaluation gives all 59 values at least four. The first S test at instruction 0 restores this positive stack before instruction 8. All earlier file operations avoided W.

For y>0, P(x,y)−1=P(x+1,y−1). Borrowing one unit at the first W test therefore increases all 59 entries and replaces 49 by 48=P(6,P(2,0)). The virtual command with cursor 1 compares and observes zero. Sixty subsequent tag-zero commands observe the 59 increased entries and 6. The last pop exposes 2 only with empty stack, so reset precedes observation. Regular epoch 2 starts with cursor 2 and hidden bottom 3.

## Imported obligations and numerical transfer

The following are the exact earlier archive inputs, identified by SHA-256. The 133-state archive digest identifies the original input. Its relevant contents are extracted in [the predecessor directory](predecessor/README.md). The upstream NF_177_Verification.zip is an external dependency, identified below by digest and in the earlier source notes.

    NF133.zip
    7570387651f7f365167b910703b4f4317e6d484ebdf8b12b433a0e8698ac10e1
    NF_177_Verification.zip
    84bd445c12bd6aedb532304fb0359b4497d0a96f38c4b6a7fccdceb2bb83f994

Use the predecessor proof documents. The earlier literal halting theorem is specific to 133 states. Its table, startup times and comparison routine are superseded here. The following imports are needed for the proposed conclusion.

1. **Command semantics and completeness.** Use dynamics.md for pairing, unpairing and the six word evaluations, with the comparison and launch above. Tag zero tests the old cache and pops while keeping the augmented parameter. Tag one performs the comparison. Tag k+2 emits one header and k+1 blocks, discarding the last rank-zero row and exposing its predecessor. The net stack gain is 6k+6. At regular boundaries a safe value is generated or obtained by iterating H on a generated value. Every even safe value is generated. Original implications have even antecedent, so detachment preserves safety. A bottom pop is followed by reset. Hence any observed 2 is generated.
2. **The reverse direction on internal codes.** Import the sweep, promotion and reset identities and the proof induction in dynamics.md. Compile the implication before the antecedent in a detachment. Serialize a detecting word as nested P(tag,P(immediate,rest)) ending at 3. For code k the cursor synchronization lemma places it after the first command of epoch P(k+3,P(0,k)). That command creates enough stack regardless of the carried parameter. Truncate at the first flag. For D the literal halting sentence, PA must prove F → D for arbitrary coded derivations. This uses induction on proof trees, words, cursor and epoch progression, and concatenation of positive finite traces, including the altered comparison descent and file induction. A check of standard derivations alone would be insufficient.
3. **The fixed theory and model.** Use transfer.md, sections on the pure model and the finite universal theory V. The application structure of a pure NF model excludes generation of 2 and gives a model of V. Hence Con(NF) gives actual divergence and Con(V). Use the exact V there, with equivalence as a predicate in logic without built-in equality. Do not substitute equivalent terms into the separating witness h.
4. **Refutations and interpretation.** Import the written PA proof Ref(V) → F in transfer.md. Review the formalized cut elimination and Herbrand extraction for this fixed universal theory and the fixed-formula list induction at arbitrary internal lengths. In the opposite interpretive direction V supplies NFU with Frege Infinity and then interprets pure NF by the fixed formulas of NFUCut.Model.dom_isNF in NFUInterpretsNFEq.lean in the 177-state archive. Check nfDom, nfEps and assignment slot 103 against the ArchiveTransfer premise in Names145.lean. The combined elaboration with the upstream development remains open. Use the PA interpretation on finite cardinals, including induction and trace coding, as in transfer.md and the arithmetic results peano and pa_induction in NFUArith.lean. No identity of type raising on all naturals is assumed.
5. **Incompleteness.** If NF proved ¬D, translate that proof into V. In the composed PA interpretation, Ref(V) → F → D would then give V its own consistency. Use the interpreted second incompleteness argument in transfer.md for this proof predicate. It requires verification of actual proofs, distribution by coded concatenation, positive introspection by formalized Σ₁ completeness of a fixed finite arithmetic fragment and translation of its proofs, and diagonalization with the code of the translated sentence. Consistency of V rules this out.

For each fixed standard M, NF can check the actual finite working prefix through M. A proof of U(132,M) would then prove ¬D by determinism, a contradiction. For n larger than 132, redirect the sole halt to n and add unused working states with self-loops. The original trajectory agrees up to terminal relabelling, provably by induction. The same argument gives the conclusion at each such n.

These are written mathematical dependencies. The finite checker does not verify the imported arguments or the arithmetization. The source notices and pins in SOURCES.md of the earlier proof apply, including credit to R. Gutin for the 159-state method and to R. Gutin, E. Glazer and contributors for the 177-state verification and interpretation. GPT-6.3-Astra carried out the AI work for this proposal. Separate AI checks covered the physical interface and comparison arithmetic. No human sign-off or complete formal verification of this result is represented.
