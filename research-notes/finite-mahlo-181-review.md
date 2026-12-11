# Independent audit of the 181-state finite-Mahlo bound

11 December 2026. Review of [ae12499, lines 24–68](https://github.com/elliotglazer/busy-beaver/blob/ae12499caa7380e060f7a070cecea8b1f6f04c71/research-notes/counting170-cs181.md#L24-L68). This report concerns ordinary BB only. The [revised proof](counting170-cs181.md#the-finite-mahlo-printer) incorporates these findings. A [subsequent manuscript audit](nf-manuscript-audit-181.md) addresses the set-theoretic dependencies and gives a separate route back to pure NF + CS. The three reviews predate that addition.

Let $M=\mathrm{ZFC}+\{\exists\kappa\;(\kappa\text{ is }n\text{-Mahlo}):n=0,1,\ldots\}$ with 0-Mahlo meaning inaccessible. The proof checker recognizes separate numeral instances, allowing the axiom index to vary with the proof. Let $S$ be pure NF with unrestricted Cantorian Sets and $A$ the choiceless NFU theory with Dedekind Infinity and unrestricted Cantorian Sets. Let $H$ denote an actual finite blank halting history for the archived table, existentially quantified. The audited conclusion is

$$
\mathrm{EFA}+\mathrm{Con}(M)\ \vdash\
\forall b\;\neg\mathrm{Prov}_M(\ulcorner BB(181)=\dot b\urcorner).
$$

This does not cover an arbitrary single fixed Mahlo order. The target is ordinary first-order consistency with unrestricted cuts. A result about the absence of proofs assigning a numeral value does not by itself exclude proofs of halting.

**Verdict.** All three reviews give a conditional pass at paper level. No reviewer found a need for a stronger outer theory. The chart calibration, Holmes–Wilshaw typed construction and choiceless BF interpretation remain substantive inputs. The three reviews are independent analyses by agents, without end-to-end formal verification. The most important details to make explicit are the single variable-length ZFC lemma, the full support frame, and reuse of witnesses on equal prefixes.

## Three review tracks

The three reviewers were assigned the same pinned proof independently. Each was asked to evaluate the complete inference with a different emphasis. The discussion below records a synthesis and the proof details needed to check their assessments.

| Reviewer focus | Result | Specific checks |
|---|---|---|
| Syntax | Conditional pass | Replayed the verifier and checked the changed probe, fixed-rank reduction, single indexed axiom and diagonal step. |
| Products | Conditional pass | Checked the type-realization club, old-language extension, dummy positions and width. Relied on the machine calibration and BF comparison. |
| Support | Conditional pass | Matched table and boot independently. Reviewed strong supports, graph representation, and v15 lines 7714–7980, 9900–10066 and 10081–10440 for the reverse comparison. |

### Syntax and the outer theory

The direction needed in EFA is $H\to\neg\mathrm{Con}(M)$. An unrestricted PRA transformation of $S$-refutations is insufficient. The input to this transformation is much more specific.

1. A history of $t$ moves bounds the occupied unary frame by $O(t+1)$. Parse completed commands with a list of references to theorem lines. On the zero column, the last extensionality row is dropped and the attempted match against zero fails. The cached variable tester remains a theorem. A decreasing binary subcode bounded by $v$ expands into at most $2^{v+1}$ nodes. Copying earlier-line references costs at most another exponential in proof-list size.
2. Name ground values separately. Prove the existence of the next value from the relevant fixed chart lemma, retaining earlier assumptions in the context. On closing the proof remove these assumptions in reverse order by existential left and a cut on that local existence statement. The unbounded propositional lines cut only on quantifier-free formulas. This avoids an existential prefix over the entire diagram. The grade measuring positive-rank cuts is bounded by the finite chart and local definitions, independently of $t$.
3. Skolemize the fixed antecedent with private witnesses. Use universal congruence clauses and atomic initial sequents. Eliminate cuts of positive rank only. With rank zero assigned to *all* quantifier-free formulas the number of elimination passes is fixed. Tree duplication, term substitution and ground instantiation at each pass have elementary output bounds. Propagate ground universal instances through structural rules, keeping required copies on contraction. The resulting propositional refutation has elementary written size $m$. This step is restricted to this printer. [Cut reduction argument](https://github.com/elliotglazer/busy-beaver/blob/ae12499caa7380e060f7a070cecea8b1f6f04c71/research-notes/efa-row-bounds-20261129/Mac173.md)
4. The set-theoretic lemma used next has variables for $m$, the list, and the order. ZFC proves it once. EFA checks only numeral substitution, a proof of the elementary index computation, the single corresponding axiom, and the propositional contradiction record. Even a unary index and a definition unfolded once per successor are elementary in $m$. In particular EFA does not evaluate a tower of height $m$ or build a set model.

### Descent and finite products

At successive cuts $\theta_0>\theta_1>\cdots$, let $L_i$ contain the typed source data, a set-like well-order and the first $i$ decision predicates. At a descent from $\theta_i$, close under witnesses for $L_i$ formulas and representatives of the realized one-types over each earlier rank. There are fewer than $\theta_i$ types over each $V_\xi$ for $\xi<\theta_i$, by inaccessibility. The resulting club meets the stationary set supplied at the preceding Mahlo order.

The first generator is $\theta_1$ in the taller structure. To get $g_{i+1}$ in $V_{\theta_i}$, realize the type of $g_i$ over $V_{\theta_{i+1}}$ in $L_{i-1}$, using the **previous** closure condition. The new predicate evaluates $L_i$ definitions. Requiring the old type in the expanded language would be unjustified. Each generator is above every surviving ordinal. Evaluation of any definable function to a surviving set chooses a member of that set. This proves both the tail and fiber properties. The descent uses satisfaction of set structures in ambient ZFC. The formula-by-formula preservation is uniform there, since all ranks contain its finite syntax.

For $r$ coordinates eliminate from the right, using $U_1$ through $U_r$. The first row predicate is definable in $L_1$ and successive predicates use just one more language each. The extra row for a dummy coordinate is constant on a tail. Extension on older definitions and extensionality preserve earlier decisions. This gives common-interval comparison, order reindexing and repeated fiber selection. A function equal to its shift is equal to its translate beyond its support span. On the disjoint end blocks fix a left tuple whose right equality fiber is large. The right block is then constant almost everywhere. No infinite filter, variable-length iteration of proof normalization, or formalized WKL conservation in EFA is needed.

### Typed support and CS

Use the [typed construction](https://randall-holmes.github.io/Nfproof/maybedetangled2-for-arxiv.pdf), especially §§3.2 and 4.2–4.6, together with the [support and comparison supplement](https://github.com/elliotglazer/busy-beaver/blob/ae12499caa7380e060f7a070cecea8b1f6f04c71/research-notes/nf-family-20261130/cs197-comparison.md). The parameters are $\kappa=\omega_1$, $\lambda=\mu=\theta$. Stratify the two antecedent tests separately. Keep one witness per complete universal prefix modulo equality, with a fixed default for inactive alternatives. Challenges to the stored graph use its two inclusions, with the first coordinate recovered from an alleged pair.

The order of choices is important.

* Fix the template for choosing a strong support for the raised input in the **whole pair frame**, including $d_0,\ldots,d_3$. Take the interval $I$ of the field, enumeration and these fixed offsets. The input-support choice must be independent of the iteration length and graph support.
* Choose $n\ge 2$ least with $1-n<\min I$. Form the iterated graph and choose a strong support for it. The raised iterated singleton output has support paths containing $d_{1-n}$. In strengthening after the first lift, the short raw-parent case contributes only atoms. The parent and interference clauses of the freedom-of-action argument then permit the prescribed actions on disjoint paths.
* If a raised input support mentions $d_{1-n}$, select both the position of the support entry and the position within its finite path by fiber selection. They are ground indices since the support length is bounded by $\omega_1$. On a later block a single entry cannot be equal almost everywhere to two distinct earlier ordinals. The earlier coordinate avoids the exceptional singleton. Consequently the input is fixed by the iterated graph stabilizer. The fixed labels form a bounded set by coding the raised points at the common root with the common support.
* In the unbounded case take a **new last coordinate only after** the graph support is fixed. The inverse image of the fixed-label set under the increasing enumeration is bounded at each earlier tuple. This contradicts the tail property. In the bounded case the cardinal is shift-fixed, hence ground. All smaller indices are ground by fiber selection. A failure of inclusion in the fixed-label set would supply one such index.
* Thus $j^{-1}(e)\circ e^{-1}$ gives the inverse shift on the enumerated labels. This alone gives the wrong graph. Take its **typed singleton**, use the original and raised shifted supports in the pair frame, and pull the graph at $d_3$ back three places. All stored points use base functions, so later tests can extend their coordinate interval without changing the result.

Use the maximum radius over **all** stored points and prefix choices. One subterm and its fixed tests increase $r$ to at most $K(r+1)$ for a fixed template constant $K$. In particular $n$ above is linear in $r+1$ and each lifting step adds bounded displacement. The bound $R=(2K)^{m+3}$ allows the final comparisons. An interval of radius $R$ has at most $2R+1$ positions. The chosen $2R+3$ Mahlo levels suffice. This is one exponentiation in $m$.

## The remaining implication and the numerical conclusion

Inside $M$, the source completeness and quotient argument supplies $\neg H\to\mathrm{Con}(A)$. Only $\mathrm{Con}(A)\to\mathrm{Con}(M)$ is then needed. The choiceless BF interpretation and passage to the class-tree theory are inputs. The v15 manuscript, lines 10721–10748, states the relevant PRA comparison. [Enayat, Theorem 2.4.9](https://arxiv.org/pdf/2008.07706#page=12) gives the reflection to all subsets used in the stationary-class argument. Iterate the fixed successor **proof** on each written index, without postulating induction in GBC on arbitrary class-quantified formulas. The PRA comparison may be used in $M$. There is no need to establish the full consistency equivalence in EFA.

Given a proposed $M$-proof with numeral $b$, EFA simulates $b$ steps. A halt yields an $M$-refutation by the outer direction. Otherwise EFA prints an $M$-proof of survival through $b$. The supplied bound and determinism yield an $M$-proof of $\neg H$. Append the fixed internal implication to obtain an $M$-proof of $\mathrm{Con}(M)$. The [diagonal proof transformation](https://github.com/elliotglazer/busy-beaver/blob/ae12499caa7380e060f7a070cecea8b1f6f04c71/research-notes/December-11-bounds.md#the-two-proof-transformations) turns that into a refutation in EFA, uniformly even for nonstandard proof and numeral codes.

## Explicit uniform lemma for the proof printer

Fix the finite Skolemized antecedent $\Gamma^*$ described in the syntax review, with universal equality clauses. Write $\mathrm{List}(u,m)$ for the arithmetic test that $u$ codes a list of ground instances of these clauses, including subterm data, of total written size at most $m$. Let $\mathrm{OK}(u,v)$ say that $v$ assigns Boolean values to the distinct ground atoms, consistently on repeats, and makes every matrix true. Allow a fresh default constant. Both tests are elementary. The required assertion is a **single** theorem of ZFC, for a fixed sufficiently large $K$,

$$
\forall m\ge 1\;\forall u\;\left(
\mathrm{List}(u,m)\land
\exists\kappa\;\mathrm{Mahlo}(\kappa,2(2K)^{m+3}+3)
\ \longrightarrow\ \exists v\;\mathrm{OK}(u,v)\right).
$$

For clarity, $\mathrm{Mahlo}(\kappa,0)$ asserts inaccessibility. The successor requires inaccessibility and stationarity of the preceding stratum below $\kappa$. Use recursion on sets of ordinals at most $\kappa$. All typed data, cut structures, product choices, codes of source definitions, parameter tuples and assignments used above are sets in the ambient ZFC proof. Induct on subterm positions with a ledger of representatives and choices. Its invariant is agreement on equal input classes, preservation of prior tests on common intervals, and the common radius bound. At each new occurrence use a previous representative for an already assigned key. Otherwise apply the active witness template, checking its residual formula and increasing the common radius as above. For the CS graph store its triple and the selected graph. With definitional pair and singleton constructors the two universal checks can be written

$$
x\in a\Rightarrow \langle x,\{x\}\rangle\in G,\qquad
p\in G\Rightarrow h(p)\in a\land p=\langle h(p),\{h(p)\}\rangle .
$$

Here $h$ also remembers the triple. These checks are used only in the positive branch. A failed antecedent uses the earlier stratified counterexample strategy. A fixed finite number of witness choices made together can be combined into one template by increasing $K$ once. Read off the atomic truth assignment on the final common interval. Induction on the propositional proof now contradicts any refutation of that list. All inductions are on ambient set codes, even if the ambient model of ZFC has nonstandard natural numbers. The proof never treats “true at each external standard length” as a universal theorem.

## Implementation and changed probe

The lead reviewer replayed the [181 package](https://github.com/wlad-svennik/notes/tree/72a78fe3fe0379f2fffd369b1da5b712d1013374/nf-machines-159-170-181) verifier. The syntax reviewer also replayed it. The table SHA-256 is `6b2980b2764d491e4adb216b6d56c2a891bbffdb2d76b7e97cdb81fb8e9b7fd4`. The result was PASS_COMPLETE with 11,137 blank steps, 63 marks, 80 source instructions to $(6,0,0,0,0,0,0,0,2)$, 2,983 issued word and instruction pairs, 4,325 controller phases, two extra zero decrements, one admitted halt route and ten engine word identities. There is no incoming edge to state zero and the initial cell is blank, so the halt at zero reading one is unreachable. The other is state 49 reading zero.

The inherited RPR lemma uses different probe points. The new $P(z)=s((zs)J)$ is valid because $(K(Ka)s)J=a$ and the final read point $J$ is fixed independently of the read argument. For $D=\mathrm{range}(s)$, both $R(z)=s(Kz)$ and $P$ map $D$ into itself. If the sample succeeds everywhere then $RPR=\mathrm{id}_D$, whence $R$ is injective and surjective. The stratified graph $\{z\}\mapsto R(z)$ witnesses Cantorianity. Otherwise a failed sample suffices, and at the forced corner cancellation would put $J$ in its own image. See the packet's Expanded_Points_And_Dual_Short, NF_Host199_Natural_Column and Probe_Read_J_Calibration. The literal replay checks the binding and the finite cases. The arithmetized unbounded simulation, typed model and BF interpretation remain mathematical arguments.
