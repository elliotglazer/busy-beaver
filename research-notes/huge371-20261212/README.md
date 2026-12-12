# ZFC with a huge cardinal in 371 states

[Binary table](replay-shared-candidate.tm) · [Replay receipt](replay-shared-receipt.json) · [Generator](make.py) · [Layout](layout.json) · [State map](quotient.json)

The table starts in state 0 on a blank tape. Its 371 working states have 742 transitions. Only state 156 reading 1 enters halt label 371. The SHA-256 of the table is `1d4f825bb4f00a749962ec5cbada45e1c339e39bba9abd031dba2fed4b89e0e9`.

Let $T$ be ordinary first-order ZFC plus a huge cardinal. Use the [measure formulation from the preceding construction](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/huge411/readme-proof.md). For some uncountable cardinal $\kappa$ and ordinal $\lambda>\kappa$ there is a normal fine $\kappa$-complete ultrafilter on the subsets of $\lambda$ of order type $\kappa$. Fineness means each point belongs to almost every seed. Normality means any function choosing a member of each seed on a large domain is constant on a large subset. Here large means belonging to the relevant ultrafilter.

For maximum first-halting time, with arithmetic interpreted on $\omega$ and ordinary proofs allowing cuts, the paper result is

$$
\mathrm{EFA}+\mathrm{Con}(T)\ \vdash
\forall n\,\neg\mathrm{Prov}_T(\ulcorner BB(371)=\dot n\urcorner).
$$

The dot denotes numeral substitution. The replay certifies finite calculations. The interpretation and the uniform proof transformations below are paper arguments.

## The two outputs

The first EXTRA output is truth. The second, $P$, asserts maximal disjoint packing and the following variant of the [411-state axiom](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/huge411/regressive-proof.md).

There are sets $X,F$. Call members of $F$ cells and members of cells seeds. For any set $R$ write

$$
E_R(t,i)\ \equiv\ \exists p\in R\ (t\in p\land i\in p),\qquad
L(R)\ \equiv\ \exists i\in X\ \exists B\in F\ \forall t\in B\ E_R(t,i).
$$

1. $X$ is nonempty.
2. For each $A\in F$ and $s\in A$ we have $s\notin X$, and some $R$ satisfies $(\forall t\in A\ \exists i\in s\ E_R(t,i))\land\neg L(R)$.
3. Any two cells intersect.
4. For every $i\in X$ some cell consists of seeds containing $i$.
5. For every $A\in F$ and every $R$, if $\forall t\in A\ \exists i\in t\ E_R(t,i)$, then $L(R)$.

Clauses 2 and 5 use exactly the same fiber test $L$. In clause 2 the forbidden color ranges over **all of $X$**. In both clauses $B$ can be any cell. There is no subset condition on a seed.

Packing requires that for every $a$ there is a $c$ consisting exactly of those $u\in a$ satisfying $\forall v\in c\ (u=v\lor u\cap v=\varnothing)$. This says $c$ is an inclusion-maximal pairwise disjoint subfamily.

## Recovering the ultrafilter

Work in ZF without Foundation, assuming $P$. The maximal disjoint subfamily clause gives Choice by applying it to the family of candidate sets $\{\langle 0,i\rangle,\langle 1,\langle i,y\rangle\rangle\}$ with $y\in A_i$, for a family of inhabited sets $A_i$. Two different candidates intersect exactly when they have the same index. Maximality therefore chooses exactly one candidate at each index. Ordered pairs remain injective without Foundation.

Put $D=\bigcup F$. Clause 2 gives $D\cap X=\varnothing$. For any function $g$ defined on $A\subseteq D$, let $R=\{\{t,g(t)\}:t\in A\}$. For $u\in D$ and $i\in X$, $E_R(u,i)$ holds exactly when $u\in A$ and $g(u)=i$. Indeed an entry containing $i$ must have second endpoint $i$ since its first endpoint is a seed. Then $u$ must be its first endpoint since $u\ne i$. This works even when some values lie outside $X$ or when $g(t)=t$.

Choose $i\in X$. Fineness yields a cell $A_0$ whose seeds contain $i$, and linkedness makes each cell nonempty. No seed in $A_0$ equals $\{i\}$, since a cover by that seed in clause 2 would satisfy $L(R)$ with $i,A_0$. This is the only singleton exclusion needed here. For a singleton whose member is outside $X$ the same argument would fail.

For any cell $A\subseteq A_0$ and $Y\subseteq A$, color $A\setminus Y$ by $i$ and each $t\in Y$ by a chosen element of $t\setminus\{i\}$. The graph code and the regressive clause give a cell contained in one side. With $Y=A\cap C$ for any cell $C$, linkedness forces the intersection side. First refine each cell into $A_0$, then intersect that refinement with any other cell. This gives directedness. Taking $A=A_0$ and $Y=A_0\cap Z$ decides each subset $Z$ of $D$. Thus the upward closure $U$ of $F$ on $D$ is an ultrafilter. It is fine, and any regressive function on a large subset is constant at some color in $X$ on a large subset by restricting to a cell and using its graph code.

## Transport to the well-founded part

The set $D_0=D\cap\mathcal P(X)$ is large. Otherwise a regressive selection outside $X$ on its complement contradicts the preceding graph argument. For each $s\in D_0$, choose a cell $A$ containing $s$ and a witnessing $R$ from clause 2. Select allowed values in $s$ on $A\cap D_0$, extending to $D_0$ with a fixed element of $s$. The cover of the nonempty $A$ ensures $s$ is inhabited. A large constant fiber would intersect $A\cap D_0$ in a large set containing a cell. Its color lies in $X$ because $s\subseteq X$, giving $L(R)$ in contradiction to clause 2.

Use Choice to fix a bijection $e:\theta\to X$ for a well-ordered ordinal $\theta$. Transport $U\upharpoonright D_0$ to $D'=\{e^{-1}[s]:s\in D_0\}$ by $s\mapsto e^{-1}[s]$. Transport each selector to a function $D'\to e^{-1}[s]$ with no large fiber. This is an assertion about every member of $D'$, which need not equal $\mathcal P(\theta)$.

Let $W$ be the cumulative hierarchy formed internally along well-ordered ordinals. It is transitive and contains all subsets of its sets. Stage bounds yield pairs, union and full power sets. The natural numbers lie in $W$, and minimal rank gives Foundation. Relativized Separation uses subset closure. Relativized Replacement first forms the ambient range and then bounds its ranks by Replacement and union. Thus $W$ satisfies ZF. Subset closure carries ambient choice graphs on $W$-sets into $W$, so it satisfies ZFC. Indeed $D'\subseteq\mathcal P(\theta)$, the transported ultrafilter is a subset of $\mathcal P(D')$, and every transported graph is a subset of $D'\times\theta$. All belong to $W$ by the same closure. Fineness and normality hold there by pulling each test back in the ambient model along $e$ and transporting the resulting fiber. The transported selectors have no large fibers in $W$ either. Use ordinary functions after transport since $D'$ and $\theta$ can overlap.

## A first-order construction of the huge measure in W

Write $U'$ for the transported ultrafilter. No member of $D'$ is finite, since a function into a finite set has a large fiber. Thus $\theta$ is infinite. Every $f:D'\to\omega$ has a large fiber. Otherwise all tails are large. On the cone containing $0$, normality makes $\max(u\cap(f(u)+1))$ constant at some $n$ on a large set. Intersect with the cone containing $n+1$ and the tail $f\ge n+1$ for a contradiction.

Let $\kappa$ be the least ordinal admitting $f:D'\to\kappa$ with no large fiber. Such a map exists by the selector property and inclusion of each seed into $\theta$. Minimality makes $\kappa$ an uncountable cardinal, and every $u\in D'$ has size at least $\kappa$. The ultrafilter is $\kappa$-complete by assigning the first failed index on the large complement of a purported failed intersection of fewer than $\kappa$ large sets. In particular $\{u:f(u)>\alpha\}$ is large for each $\alpha<\kappa$. Intersecting such tails along any shorter cofinal sequence shows that $\kappa$ is regular.

Let $d_u:\kappa\to u$ enumerate the first $\kappa$ elements of $u$ in increasing order. Put

$$
I=\{i<\theta:\{u:i\in\operatorname{ran}(d_u)\}\in U'\}.
$$

For almost all $u$, the range of $d_u$ is contained in $I$. Otherwise select a point of the difference on a large set and apply normality, contradicting the definition of $I$. For each $\alpha<\kappa$, normality gives a unique almost-everywhere value $i_\alpha$ of $d_u(\alpha)$, and also an almost-everywhere value $i_*$ of $d_u(f(u))$. All these values lie in $I$. Pairwise intersections and the large tails give $i_\alpha<i_\beta<i_*$ whenever $\alpha<\beta<\kappa$. Thus $\lambda=\operatorname{ot}(I)>\kappa$.

Restrict to the large domain on which $\operatorname{ran}(d_u)\subseteq I$. Push $U'$ forward by $u\mapsto\operatorname{ran}(d_u)$ and relabel $I$ increasingly by $\lambda$. This is a $\kappa$-complete fine ultrafilter on the subsets of $\lambda$ of order type $\kappa$. Fineness follows by definition of $I$. For normality, pull a regressive selection back and undo the relabelling. Its value belongs to $\operatorname{ran}(d_u)\subseteq u$, so it is constant on a large set. This is the first-order huge witness. $\lambda$ is itself a cardinal. Any fixed function $\lambda\to\lambda$ maps almost every seed into itself, since normality at a failing input would contradict fineness at its output. An injection into $\mu<\lambda$ would therefore inject a seed containing $\mu$ into its initial segment below $\mu$ of size less than $\kappa$.

## A fixed proof of the outputs in $T$

In $T$, well-order each given family and accept each member disjoint from all previously accepted sets to obtain the required packing. Given the standard huge measure on subsets of $\lambda$ of order type $\kappa$, let $h(u)=\operatorname{ot}(u\cap\kappa)$ on the cone containing $\kappa$ and $h(u)=0$ elsewhere. Then $h(u)<\kappa$. For every $\alpha<\kappa$, fineness and $\kappa$-completeness give a large set of seeds containing $\kappa$ and every ordinal up to and including $\alpha$, so $h>\alpha$ almost everywhere. Transport the measure by a bijection from $\lambda$ onto a family $X$ of distinct singletons. The transported seeds have size $\kappa$, so none belongs to $X$. Take $F$ to consist of all large subsets of the transported domain. Linkedness and fineness follow immediately. For any prescribed $s\in A\in F$, compose the transported $h$ with a bijection from $\kappa$ onto $s$ and code its graph restricted to $A$. No color in $X$ can have a large fiber. For clause 5 choose one allowed element of each seed on the given cell. Normality gives a constant fiber on a large subset, and the constant lies in $X$ because every transported seed is contained in $X$. This proves the required forward implication with the new common fiber.

## From the machine to the numerical bound

Use the [original proof translations and elementary bounds](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/huge411/efa498-proof.md) with the following changes. Write $H$ for halting of this literal table.

**In EFA, $H\to\neg\mathrm{Con}(T)$.** Scan a supplied first-halting trace, carrying ordinary proof references for the top, cache and stack, with truth as the default tail. Detachment and generalization append ordinary inferences. The logical, equality and rank-collection AX templates are unchanged. EXTRA supplies truth and the fixed proof of $P$ above. In this direction $T$ proves every literal $v_0\in v_0$ false by Foundation. Terminal NIP supplies a proof of that literal, hence a refutation. For a trace of length $t$, unary fields at actual boundaries are bounded by $2t+O(1)$. The fixed constructor block and polynomial pairing give a fixed polynomial bound $r(t)$ for local intermediate values after enlarging constants. Formula trees have at most $2^{r(t)+1}$ nodes by decreasing subcodes and binary branching. Template insertion, renaming, line references and coding the at most $t+O(1)$ blocks cost a fixed number of further exponentials. These bounds allow bounded induction on the supplied history in EFA.

**In $T$, $\neg H\to\mathrm{Con}(T)$.** Use the [parameterized derivation rules](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Logic/Derivability.lean) with the two outputs truth and $P$. The proof-word compiler still selects either EXTRA result, and the startup word still saves its top. A native proof of code 1 would therefore give a halt through the enumerated command words. Under nonhalting the [witnessed theory](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Omega/NativeTheories.lean) is consistent, since its axiom stamps give native proofs and the logical translator sends any refutation to code 1. Take a Henkin set model in $T$.

Here the [named translation](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Logic/NamedTranslation.lean) reads the designated membership token $(0,0)$ as logical falsity. The replay checks that all 32 diagonal membership occurrences are exactly this token. Thus the second output supplies $P$ without assuming irreflexivity in the model. The [truth-prefix argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/subtle315/foundation-free-proof.md) recovers extensionality, the container and range collection from AX alone. Naming parameterized relations with fresh labels and padding their codes gives collection uniformly for every host-coded formula. Partial identities give Separation and functional relations give Replacement. The remaining ZF axioms except Foundation follow from the same container argument. Apply the interpretation above to this set model. Its $W$ cuts out a set-sized structure in the host, with schema instances checked by relativization on host formula codes. Soundness for that structure gives ordinary $\mathrm{Con}(T)$. The argument uses the model's own ordinals throughout.

**Exclusion of numerals.** In EFA with $\mathrm{Con}(T)$ the first implication gives $\neg H$. Given a purported $T$-proof of $BB(371)=\dot n$, print a $T$-proof of the bounded computation showing no halt through step $n$. Its direct history uses $O((n+1)^2)$ bits and the printer is elementary. Specializing the asserted upper bound to this table then gives a proof of $\neg H$. Appending the second fixed proof gives a $T$-proof of $\mathrm{Con}(T)$, contradicting [formalized second incompleteness](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/sefa-bb-determination-20261127/NUMERICAL-DETERMINATION.md). This works uniformly in $n$ and requires no elementary bound on compiling an arbitrary refutation into a run.

## Reproduction

Use Python 3.10 or newer with assertions enabled, the [native compiler directory](https://github.com/elliotglazer/busy-beaver/tree/c284f70945681f51bd42ba4b390acf6010967262/research-notes/efa-row-bounds-20261129/i0-native), and a Git checkout containing [the pinned donor commit](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451). From an empty scratch directory run

```sh
python -B path/to/make.py path/to/i0-native path/to/BusyBeaver
```

The generator reads the layout and quotient beside it and writes the table and receipt in the current directory. It compares the classical simplifications by double-negation elimination and contraposition, decodes the emitted formula with binder scopes, and checks the stack result. The replacement starts with two scratch clears and a push. It leaves the incoming top and truth below $P$. The 451 operations give tree height 85 and maximum zero run 7. The decoder replay checks 449 contexts, with runtime arms followed through the next dispatch. Every constrained arm must preserve write, motion and mapped successor under the quotient. The 127 startup frames agree through step 149047. Beyond startup the simulation uses the donor register contracts and the checked decoder interfaces. The final checks enforce the table digest, row ordering, state count and unique halt edge.
