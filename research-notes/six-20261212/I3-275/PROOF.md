# A 275-state machine for ZFC + I₃

Let $T$ be ZFC with the assertion that for some nonzero limit $\lambda$ there is a nonidentity elementary embedding $j:V_\lambda\to V_\lambda$. Elementarity uses set satisfaction on internal formula codes. Take $BB(n)$ to be the greatest first-halting time of an $n$-state binary machine on blank input. For ordinary first-order proofs the result is

$$
\mathrm{EFA}+\mathrm{Con}(T)\ \vdash\
\neg\exists b\,\exists p\ \mathrm{Proof}_T(p,\ulcorner BB(275)=\bar b\urcorner).
$$

The construction modifies James Chang's [276-state machine and paper](https://github.com/jamesyc/BusyBeaver/blob/5a58ed23d817e2ba28cb8ed06647ce66de36041e/I3-276/paper/i3-276.tex). The local files check the finite machine and its register program. The mathematical transfer below is a paper argument. Chang's upstream Lean development concerns the predecessor.

## The state saving

[The table](machine.tm) has SHA-256 `e3254d66df1cd5967ed81dad31e53d26783f96c6b31423a9a05eab97ac4513a4`. The tape is two-way infinite and initially zero. Start in state 0. Each row gives state, read bit, write bit, direction and target. The only halt transition is $(107,0)\mapsto(0,R,275)$.

Use the labels of [Chang's table](https://github.com/jamesyc/BusyBeaver/blob/5a58ed23d817e2ba28cb8ed06647ce66de36041e/I3-276/data/i3-276.tm). Redirect exactly these four targets, preserving the scanned bit and moving right on each.

| State | Read | Old target | New target before renumbering |
|---:|---:|---:|---:|
| 246 | 1 | 200 | 241 |
| 250 | 0 | 254 | 258 |
| 250 | 1 | 255 | 159 |
| 261 | 1 | 150 | 255 |

Delete the now unreachable state 254 and decrease every greater label by one, including the halt label. The change trades a longer instruction sequence for a smaller decoder by reusing a prefix already available at state 241.

In Appendix A of Chang's paper write $N(x,y)$ for NAND, $x\wedge y=\neg N(x,y)$ and $U=N(\neg E,E)$. Only the third factor of the six-factor bundle changes. Replace

$$
 B_3=N(d\cdot J,J\cdot\neg d)
 \qquad\text{by}\qquad
 B'_3=N(J^\smile\cdot(d\cdot J),\neg d).
$$

Here $d$ still ranges over terms all of whose tags are at least three. With `p` for product, `v` for converse and `n` for complement, the prefix instruction string changes from `NpdJpJnd` to `NpvJpdJnd`. The number of occurrences of each capture is unchanged. The extra converse requires two arity increments, four tag increments and two 18-site field comparisons. The 42 extra sites are shared through the decoder.

## Finite checks

Run `python -B verify.py` with Python 3.9 or newer. The checker reconstructs the predecessor by reversing the patch and checks its exact SHA-256 before applying the forward patch. To regenerate the table directly from the pinned LF file, run `python -B verify.py path/to/i3-276.tm --write`. Omit `--write` to compare without writing. These two scripts need only the Python standard library.

* [verify.py](verify.py) checks both literal blank runs through step 106,890. Each ends in state 78 at cell 8, with left word `1111101` read left to right, then 198 ones from the head, zero and eleven copies of `01`, with zeros elsewhere. It checks the entire 31-state closure of the register selectors up to the two return scans and equality of the two sets of register transitions.
* At a boundary the checker uses the eight cells immediately to the left, including a blank, and the 64 header cells starting at the head. It traces literal steps to a jump return, the unique halt or the right boundary in a named register selector. For a register operation it resumes at the rightmost header cell in state 83 for increment or positive decrement, and also in state 71 for the zero branch of a test. It checks restoration of the left word, head and boundary state on every continuation. Both branches enter the enumeration. Additional padding is immaterial because the selectors scan ones right and the return states scan ones left. The unchanged unary-block calculation of §2 of Chang's paper therefore applies at every register value. Each increment and each successful decrement adds one padding cell.
* [program.py](program.py) builds the ten actual prefix templates, their trie and the surrounding register program following [Search/Program.lean](https://github.com/jamesyc/BusyBeaver/blob/5a58ed23d817e2ba28cb8ed06647ce66de36041e/I3-276/formalization/I3_276/Search/Program.lean). It uses the [physical tag permutation](https://github.com/jamesyc/BusyBeaver/blob/5a58ed23d817e2ba28cb8ed06647ce66de36041e/I3-276/formalization/I3_276/Calculus/Relabel.lean), which preserves the guard. The identity-versus-associativity fork still uses the saved dictionary suffix. All other branching forks read the stream. The checker follows each unconditional jump chain to its end, rejecting cycles. It then constructs an onto map from source instructions to the remaining physical addresses preserving the entry, operation, register and each ordered exit. Identical continuations can share addresses. Induction on steps in either direction gives the same run at corresponding instructions. Each physical instruction takes positive time.

| Working states | Header addresses | Increments | Tests | Jumps | Halts | Source instructions before sharing |
|---:|---:|---:|---:|---:|---:|---:|
| 276 | 11,130 | 3,000 | 5,434 | 2,695 | 1 | 8,652 |
| 275 | 11,172 | 3,012 | 5,454 | 2,705 | 1 | 8,684 |

## Why both guarded factors give the same calculus

For either program take the ground term algebra modulo its own congruence of finite contextual derivations using the dictionary rows. A class is guarded if it has a guarded representative. Use the two coverage properties in [Dictionary.lean](https://github.com/jamesyc/BusyBeaver/blob/5a58ed23d817e2ba28cb8ed06647ce66de36041e/Turing/Calculus/RelationEquations/Guarded/Dictionary.lean). Any ordinary triple $a,b,c$ can occur together, and each guarded $d$ can occur in the fourth slot. The nine unbundled rows ignore the fourth slot, so the Meredith identities give the Boolean laws first. In particular $U$ is top and $N(x,y)=U$ means $x\wedge y=0$. A meet is top exactly when each factor is top. Split the bundle for each dictionary word. Five factors depend only on the ordinary triple and the remaining factor depends only on $d$. Thus the two separate coverage facts suffice to obtain every factor at every required valuation.

Write $x\perp y$ for $x\wedge y=0$. The unchanged second factor says

$$
 a^\smile\cdot\bigl(\neg(a\cdot b)\wedge c\bigr)\perp b.
$$

Consequently $(a\cdot b)\perp z$ implies $(a^\smile\cdot z)\perp b$ by taking $c=z$. Apply this implication twice to $(a\cdot I)\perp\neg a$. The result is $(a^{\smile\smile}\cdot I)\perp\neg a$, so right identity gives $a^{\smile\smile}\le a$. Converse commutes with complement by the converse-NAND row at equal arguments, since $N(x,x)=\neg x$. Applying the same inequality to $\neg a$ gives the reverse inequality. This establishes double converse using only the common rows and the second factor.

* From $B_3=U$ take $a=J$, $b=\neg d$, $z=d\cdot J$ in the implication. This gives $(J^\smile\cdot(d\cdot J))\perp\neg d$, hence $B'_3=U$.
* From $B'_3=U$ take $a=J^\smile$, $b=d\cdot J$, $z=\neg d$. Double converse gives $(J\cdot\neg d)\perp(d\cdot J)$, hence $B_3=U$.

Reassemble the bundle. Each quotient satisfies the other's dictionary rows. Induction over contextual derivations gives both inclusions of congruences. In particular this comparison works on internal syntax inside $T$, before any representation theorem is applied.

## Ordinary numerical bound

**From a supplied halt.** Follow the [276-state extraction](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/rank-embeddings-469-276.md#i3-at-276). The finite header checks and unchanged register algebra let EFA mark each instruction and trial in the given history by bounded induction. The arity deficit recovers the omitted common subtree of converse-NAND and the two omitted common subtrees of associativity. The changed bundle is compared in full. The fourth capture adds three to every tag. Keep the chain of successful contextual rewrites from the latest reset to $D$ (code 4) through the accepted proposal $J$ (code 1). With $t$ supplied steps there are at most $t$ positive-time instructions. Registers are bounded by the touched cells and raw capture lengths by the consumed stream and the pending arity count. An exponential bound on flat syntax and trace annotations suffices.

Use the [ordinary proof printer for the rank embedding](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/efa-row-bounds-20261129/I3.md). In $T$ code the witness, its rank and transitive closure by a set of ordinals $a$. In $L[a]$ the same $X=V_\lambda$ and $j$ are recovered. Use the first covering rank selector for the subset relation and the definable least witness elsewhere. Only the preservation check changes. A pair in $J^\smile\cdot(d\cdot J)$ has the form $(j(x),j(y))$ for $x,y\in X$ with $d(x,y)$. For guarded $d$, the same three-variable translation records which variables lie in $X$ and the equality pattern on the remaining slots. Outside $X$ the seed membership relation is empty, and at one binder only constantly many old or fresh outside cases are needed. Elementarity on $X$ yields $d(j(x),j(y))$. This proves $B'_3=U$ directly. The new formula adds only fixed syntax around the two copies of $d$. The existing elementary bounds for the selector, finite satisfaction biconditionals, scheme instances and contextual congruence proofs apply without iterating any search for an old derivation. The diagonal and graph differ at a moved point. Thus EFA verifies an elementary transformation from a supplied halt to an ordinary $T$-refutation.

**Inside the target.** In $T$ the scheduler and parsing arguments of §3 apply to the revised rows. The guarded comparison is still a full prefix comparison with the identical capture scheme, and its trie branch has the same selectors. Any finite dictionary derivation can therefore be assembled into a trial list, and any accepted list gives a derivation. By the two congruence inclusions, nonhalting of the new machine implies nonhalting of the old one. Section 4 gives consistency of the Craig-padded arithmetic presentation. For the passage to ordinary consistency, use the [graph-model argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/efa-row-bounds-20261129/I3.md#the-interior-consistency-implication). An internal graph refutation would certify a padded false axiom. Otherwise completeness gives a set model of the graph theory, and the unchanged filter and set-model recovery yields a model of $T$ on internal syntax. Thus $T$ has a fixed proof that nonhalting of this machine implies ordinary $\mathrm{Con}(T)$.

Finally EFA with $\mathrm{Con}(T)$ excludes halting by the forward printer. Given a purported $T$-proof of a numeral value $b$ for $BB(275)$, EFA can print in $T$ the finite verification through step $b$. Combining the proposed bound and that verification gives a $T$-proof of nonhalting. Append the fixed implication and use the [formalized second incompleteness argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/sefa-bb-determination-20261127/NUMERICAL-DETERMINATION.md). This contradicts $\mathrm{Con}(T)$.
