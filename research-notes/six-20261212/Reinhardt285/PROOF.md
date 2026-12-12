# ZF with a Reinhardt cardinal in 285 states

[Transition table](machine.tbl) · [Extended TNF](machine.tm) · [Regenerator and certificate](verify.py) · [File digests](SHA256SUMS)

The machine has 285 working states on a two-way blank binary tape. Start in state 0. All working states are graph-reachable. There are 569 defined transitions and a single halt at state 44 reading zero, counted as the final step. The SHA-256 of the multi-line table is f42b2c419da9c58c7ccafc4884944ab2f0a67fabdba4e5122095d29c13730223.

Use the same ordinary first-order theory $T$ as [maxilism’s 287-state construction](https://github.com/maxilism/busy-beaver-research/blob/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones/nodc/PROOF.md). It asserts a nonidentity elementary embedding of the universe into itself. Separation and Collection allow the graph predicate and elementarity is a scheme for pure formulas. There is no choice or dependent choice assumption. For first-halting-time Busy Beaver the claim is

$$
\mathrm{EFA}+\mathrm{Con}(T)\vdash
\forall b\,\neg\mathrm{Prov}_T(\ulcorner\mathrm{BB}(285)=\dot b\urcorner).
$$

The simulation below transfers the two separate proof transformations from [the ordinary-consistency argument for the 287-state machine](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/contextual-287-336-339.md). Those mathematical arguments remain paper proofs.

## Reproduction

Use Python 3.10 or later and the [upstream verification directory at 105a508ab](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones) with original LF bytes. The certificate validates the pinned manifest and the hashes of its entries before importing any upstream modules. It reconstructs both encodings from the old table and compares every byte with the supplied files. The optional output directory must already exist and contain neither output file.

    python -B verify.py PATH-TO/reinhardt-287-336-milestones
    python -B verify.py PATH-TO/reinhardt-287-336-milestones --emit EMPTY-DIRECTORY

## Change to the decoder

Use the compact nodes of the original builder for trial 61 with the supplied no-DC gate order. Preserve the two streams of register primitives under nodes 228 and 271. Every binary node denotes concatenation. The search extracted repeated substrings of complete operations and varied the set of substrings to share, charging one internal node per binary concatenation. For each candidate dictionary, shortest-path parsing minimizes the cost of spelling each word in terms of shorter selected words. A second dynamic program chooses parentheses with a bound on left descents. This changes the address grammar. No optimality claim is needed.

[The layout](layout.json) gives the complete result independently of the search. Labels below 300 denote unchanged upstream nodes. The pairs in order define nodes 300 through 426, each using earlier nodes. The first replacement root is 409 and the second is 426. For example node 329 joins $(85,70)$ to $(52,99)$ and appears under both 330 in the main axiom stream and 415 in the elementarity stream.

The reuse map associates old logical nodes with old decoder states. For each new pair the physical implementation moves left preserving the bit. Since the address bits are complemented, read zero selects the right child. The two bare increment leaves use their original physical instruction arms, as given by the regenerator. In the old table redirect the zero arms of states 234 and 274 to the new roots, then retain the reachable states in increasing order. Of 287 old states, 158 remain. The 127 new states give 285 in total. The previously shared context-dependent operations, including the two meanings of state 85, are checked at their new addresses. Logical internal nodes decrease from 251 to 249 and maximum depth from 40 to 30. A total of 6,052 instruction addresses change.

The verifier compares the primitive lists and the resolved register instructions, including all successor sites, with and without inlining of clear loops, in logical and physical register order. Both address guards pass. The upstream verifier checks all 6,228 sites at widths 40 and 181 on both tables and also at width 30 on the new table. A separate physical traversal at width 64 compares the actual instructions. This handles possible bypasses even if two different implementations would both be allowed by the upstream verifier.

## Coupling the two computations

Write $H_k$ for existence of a finite blank-tape halting history of the indicated table. We show $\mathrm{EFA}\vdash H_{285}\leftrightarrow H_{287}$.

Literal blank runs on both tables reach state 36 at head position $-3$ after 7,263 steps with the original site 12 frame at width 40. At step 71,879 both reach the clean command at site 21, width 181, logical registers $(2,0,0,0,0,0,0,0,0)$. The checks compare every occupied cell to the prescribed frames. From that point couple root configurations having the same instruction site, unary registers and width. The two addresses may encode that site differently.

At width 64 the independent traversal checks 21 direct jumps with their exact destination windows, one halt, and 6,206 selector crossings. For each crossing it identifies the same physical selector in both machines. It checks the exact return window and successor after success, and also after a zero test for every decrement. In all cases the head remains in the finite window up to the recorded exit. A selector reaches the gate with both boundary cells equal to one and scans unchanged ones outward in a self-loop. The two return states, 27 and 28, scan unchanged ones inward. Inserting additional padding just inside the gate therefore extends exactly those traversals. A jump or halt never reaches that gate. This proves the same correspondence at every greater width.

The exterior hardware passes the pinned transition checks and is identical under the state renaming. Here are the relevant run identities for the width invariant. Beyond the double-zero gate the file has nine blocks of $v+1$ ones separated by zeros. A selector skips ones and drops one index on each zero. For increment, the two copy states fill the selected delimiter and move each remaining delimiter one cell outward by exchanging a zero with the next one. The final blank terminates this pass and the test state leaves the success marker. On decrement state 2 passes the first one. State 3 erases the next one for success, or sees a separator on a singleton and starts the zero return. The zero return scans inward, crossing each single separator until the gate and resuming in state 28 with the same width. On success states 5, 4, the second copy state and 3 shift the marker inward across a run of ones. At a separator the marker becomes the new separator and the process continues on the nearer block. At the gate state 4 fills the inner zero and resumes in state 27 with one more padding cell. These identities follow by iteration on a run and then over the fixed nine blocks. In particular the width never decreases. The extra padding cell on success is covered by the same return self-loop. Thus equal selector events give equal updated files and widths, and the recorded return sites give the next coupled configurations.

For a supplied halting history of length $t$, the number of completed instructions is at most $t+1$ and the tape span is at most $2t+O(1)$. The matching exterior segments have equal lengths, as do all added padding scans. The fixed-width legs on each side have a constant bound. Hence the other history has length at most $C(t+1)$ for a fixed $C$. A flat rectangular history and the boundary list have elementary encodings. Bounded induction on the supplied instruction boundaries verifies the translated history in EFA in either direction.

## Numerical conclusion

The predecessor argument gives an elementary proof printer taking a supplied 287-state halt to an ordinary $T$-refutation, and a fixed $T$-proof of $\neg H_{287}\to\mathrm{Con}(T)$. Compose the first with the simulation from 285 to 287. Use the reverse simulation inside $T$ for the fixed implication $\neg H_{285}\to\mathrm{Con}(T)$. Neither step adds a choice axiom.

In $\mathrm{EFA}+\mathrm{Con}(T)$ the first transformation excludes an actual 285-state halt. For any numeral $b$ the finite continuing prefix through $b$ can therefore be printed as an ordinary $T$-proof with elementary bounds. Together with a proposed $T$-proof of the exact Busy Beaver value $b$, it would yield a $T$-proof of $\neg H_{285}$ and then of $\mathrm{Con}(T)$. Formalized second incompleteness contradicts this. The executable certificate verifies the finite machine comparisons. The unbounded simulation and numerical argument have no proof-assistant certification here.

The table and verification material adapt maxilism’s [upstream work](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones), © 2026 maxilism, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The reassociation, physical edits, transfer argument and independent checks are AI-assisted modifications. No endorsement is implied.
