# ZFC with a Woodin cardinal in 421 states

[Binary blank table](replay-shared-candidate.tm) · [Replay receipt](replay-shared-receipt.json) · [Regenerator](make.py) · [Layout](layout.json)

The table has 421 working states, 842 binary transitions and a single transition to halt. Its SHA-256 is `38ece66874ff17f90fbcb67f43d1235a0075e2fd900e5c1e28f05af78e09938e`.

## Formula

This is a variant of [the 450-state comparison argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/woodin450/sat-proof.md). Use the same Choice sentence and the same directed-graph homomorphism test as there. Replace the comparison order by proper inclusion and omit Foundation from the two EXTRA outputs. The first output is truth. The second says Choice and the following.

There is a set $d$ such that for all relations $R,S$, if for every $i\in d$ some $j\in d$ with $j\not\subsetneq i$ has an assigned carrier $S(j,g)$ satisfying $g\subseteq\mathcal P(j)$, then there are $i,j\in d$ with assignments $S(i,g),S(j,h)$ and
$$
\operatorname{Hom}_R(g,h)\quad\longleftrightarrow\quad j\not\subseteq i.
$$
The graph on each carrier is the restriction of $R$. A homomorphism witness in the sentence is a relation total from $g$ into $h$ whose related pairs preserve $R$ on all edges. A function can use its graph. Conversely Choice picks one permitted output per input. Choice itself is expressed by a relation which picks exactly one member from each nonempty set in a given family. Explicitly, for every $a$ there is $f$ such that for $x\in a$ and each dummy element of $x$, some $y\in x$ satisfies $f(x,y)$ and all $f(x,z)$ imply $y=z$. All binary relations are represented by sets of Kuratowski pairs.

In ZFC with a Woodin cardinal take that cardinal for $d$. Proper inclusion on ordinals agrees with strict ordinal order. Choice selects one permitted carrier at every index in a cofinal subset. Each carrier is small since the cardinal is inaccessible. The cofinal subset has the same order type as the cardinal. [Wilson, Corollary 1.7(2)](https://arxiv.org/pdf/1907.00284#page=4) rules out exactly the pattern with homomorphisms iff the target index is at most the source index. This proves the displayed requirement.

## Converse without Foundation

Work internally in ZF without Foundation, with the new output sentence. Use [the truth-prefix interpretation](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/subtle315/foundation-free-proof.md) to obtain this ambient theory from the native Henkin model. In particular designated $(0,0)$ membership tokens denote logical falsity in the named translation. The regenerator checks all explicit diagonal membership tokens and reserves labels 6, 7 and 8 in every call to [the function-value macro](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Commands/Assembly.lean#L14-L28). Its only membership literals besides bottom have the forms $s\in p$, $x\in s$, $a\in s$ and $p\in g$ with $p,s,a$ assigned 6, 7, 8 and all input labels outside that triple. It says some $p\in g$ has as elements exactly the sets $s$ containing $x$ with $s\subseteq\{x,y\}$. By Extensionality this is precisely the Kuratowski pair. Pair injectivity follows by taking the intersection and union of the pair's members, then distinguishing whether the union is a singleton. Neither step needs Foundation.

Let $W$ be the class of sets in the cumulative hierarchy built along genuine well-ordered ordinals of this ambient model. As in that interpretation it satisfies ZF. Every subset of a member of $W$ is in $W$. Thus Choice passes to $W$ by restricting a choice graph to its required inputs and outputs. Ordinals and all comparisons of cardinalities between sets of $W$ agree, since every possible bijection is a subset of a product in $W$. We will prove the Woodin conclusion in $W$. The original $d$ need not be in $W$.

Well-order $d$ by Choice. In that order successively take the first member strictly containing all earlier choices as subsets. Stop when no such member exists. The recursion terminates before the Hartogs ordinal of $d$. It gives a chain $(c_\xi:\xi<\lambda)$ strictly increasing by inclusion without a common strict upper bound in $d$. Neither does any cofinal subsequence have such an upper bound. Consequently assigning eligible carriers exactly at a cofinal subsequence satisfies the hypothesis of the sentence. On those indices the comparison $c_\eta\not\subseteq c_\xi$ is precisely $\xi<\eta$.

The empty chain is impossible by the empty assignment. For a last element assign an empty graph only there. It has a self-map, contradicting the conclusion. At a limit $\lambda$ choose
$$
b_\xi\in c_{\xi+1}\setminus c_\xi\qquad(\xi<\lambda).
$$
These are distinct and all $b_\xi$ for $\xi<\eta$ belong to $c_\eta$. In particular their singletons are eligible vertices there. At $\lambda=\omega$ place disjoint directed cycles of length $2^n$ on successive finite blocks of those singletons and assign them to increasing indices beyond their blocks. A homomorphism exists precisely when the target length divides the source length, again impossible.

Now put $\mu=\operatorname{cf}(\lambda)$. For $a<\lambda$ let $A=\{b_\xi:\xi<a\}$. If $2^{|a|}\ge\mu$ in $W$, transport the [rigidly labelled graph sequence](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/woodin450/cofinal-proof.md) on $\mu$ from $W$ to disjoint blocks of $\mathcal P(A)$ using the displayed injection. This fits since $\mu\cdot\mu=\mu$, and each block is eligible at any index at least $a$. Assign them at strictly increasing cofinal positions above $a$. Use the union of their edge relations and exactly those assignments. Homomorphism existence is preserved in both directions under relabelling. Any ambient map between the original graphs belongs to $W$ by subset closure. The sequence therefore has precisely the forbidden comparison pattern, a contradiction. So $2^{|a|}<\mu$ for every $a<\lambda$. Taking $a=\mu$ if $\mu<\lambda$ shows $\lambda=\mu$. Thus $\lambda$ is inaccessible in $W$.

If it were not Woodin there, take Wilson's forbidden sequence in $W$. By regularity, use disjoint ordinal blocks below $\lambda$ for its vertices and pick cofinally increasing positions past the respective blocks. Map ordinal $\xi$ to the singleton of $b_\xi$ to get eligible vertices. The same relabelling argument gives the contradiction. Thus $W$ interprets the target theory. All these arguments take place in the model, with its own ordinals and naturals. No external well-foundedness of its membership relation is required.

## Checks

The classical normalizer uses double-negation elimination and contraposition. The regenerator compares the two de Bruijn formulas after those rewrites. The layout specifies a choice of fresh binder name at each quantifier and a binary association of complete native operations. The checker replays the actual emitted word, including stack cleanup and preservation, and compares its de Bruijn reading to the new sentence. The instruction tree has height 85 and longest zero run 7. Both arms of every required decoder context are checked against the untabulated operations before the quotient, then every covered transition is checked against that quotient. A SAT search reduced the 422-state greedy quotient by one further state. The regenerator uses [the fixed quotient map](quotient.json) and checks every required arm directly, including all successor identifications. All 127 startup frames match. The receipt gives the exact operation and context counts.

The donor's fixed interpretation, formula printer and EFA computation bounds therefore apply with the revised constants. For T equal to the indicated ZFC extension, EFA proves that a halting history yields an ordinary T refutation. In T, nonhalting entails ordinary Con(T). As in the predecessor's argument, EFA + Con(T) consequently proves that no T proof gives a numeral value for BB(421). The uniform metatheoretic steps are paper arguments. The finite replay checks the implementation.

## Reproduction

With Python 3.10 or newer, pass the [native compiler directory](https://github.com/elliotglazer/busy-beaver/tree/c284f70945681f51bd42ba4b390acf6010967262/research-notes/efa-row-bounds-20261129/i0-native) and a local checkout of [the donor repository](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451) containing the indicated commit. The regenerator reads the saved layout next to it and writes the new table and receipt in the current directory. Run in an empty scratch directory to compare independently with the saved files.

```sh
python -B path/to/make.py path/to/i0-native path/to/BusyBeaver
```

The [independent review](review.md) checks the direction of the comparison, the cofinal subchain and the transport of homomorphisms. It also records a second regeneration of the table.
