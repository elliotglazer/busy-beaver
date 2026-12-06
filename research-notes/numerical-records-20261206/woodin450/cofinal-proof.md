# A 457-state Woodin machine

The binary transition table
has 457 nonhalting states and 914 rows. The compiler receipt
records SHA-256 `3079882aafa7214a8b708b403b7816d54bb6d0b8ab22f60d17230cf0a8db2530`,
558 decoder contexts, and 127 bootstrap frames. The separate halt is 457.
The source uses the same ZF proof search, Foundation
leaf, and explicit Choice sentence as the [480-state version](wilson-proof.md).

## The graph axiom

There exists an ordinal $d$ with the following property. Take any edge
relation $R$ and any assignment relation $S$. Suppose every $i<d$ has some
$j$ with $i\le j<d$ and some $g\subseteq\mathcal P(j)$ with $S(j,g)$.
Then there are $i,j<d$ and $g,h$ assigned to those indices for which
$\operatorname{Hom}_R(g,h)\leftrightarrow i<j$. Here each carrier carries
the induced graph of $R$. The conclusion may use any assigned carriers.
The proof can always choose two that meet the power-set condition when
using the axiom of a Woodin cardinal. A counterexample can restrict $S$
to the chosen graph sequence.

## At inaccessible cardinals

If $d$ is inaccessible, a cofinal subset has order type $d$ and
$|\mathcal P(j)|<d$ for all $j<d$. Choice selects an eligible carrier
at each of a cofinal set of indices. A Woodin $d$ gives the comparison
pair by [Wilson, Corollary 1.7(2)](https://arxiv.org/pdf/1907.00284#page=4).
Conversely, suppose Wilson's forbidden $d$-sequence exists. Relabel its
graphs on disjoint bounded ordinal blocks below $d$. By regularity we can
choose strictly increasing cofinal indices $j_\xi$ above the entire
block for $\xi$. Each vertex is an ordinal below $j_\xi$, hence a subset
of $j_\xi$. Use only those indices in $S$. Their comparisons reproduce
the forbidden sequence exactly.

## Why the graph axiom forces inaccessibility

For an infinite cardinal $\mu$ there is a sequence $(G_\xi:\xi<\mu)$
of directed graphs of size $\mu$ such that $G_\xi\to G_\eta$ iff
$\eta\le\xi$. To see this, take a binary relation $D$ on $\mu$ whose
only endomorphism is the identity. Existence in ZFC is the
[Vopěnka–Pultr–Hedrlín rigid-relation theorem](https://www.dml.cz/bitstream/handle/10338.dmlcz/105005/CommentatMathUnivCarol_006-1965-2_2.pdf).
Adjoin to $(\mu,D)$ a unary predicate for $[\xi,\mu)$. The same underlying
binary relation forces a homomorphism to be the identity. The identity
preserves the predicate in the indicated direction precisely for
$\eta\le\xi$.

Here is the conversion to a single directed graph. Take a data token for
each element. For each ordered pair in $D$ add an edge token $e$ with
arrows to private left and right port tokens. Give these ports one arrow
each to the corresponding data tokens. Glue two private directed cycles
to each token at its base, one of length 31 and the other of length
37, 41, 43, or 47 according to its type (data, edge, left, right).
At a marked datum glue a third private cycle of length 53. The graph on
tokens alone is acyclic. Every closed walk stays in a single cycle
bouquet. A closed walk of any listed length must traverse a single cycle
of that length: all six lengths are below twice the shortest. Only the
base lies on closed walks of both required lengths. Every homomorphism
therefore respects types, marks, and the ports witnessing an actual
$D$-edge. Conversely a homomorphism of the two-predicate structures
extends by the corresponding tokens, ports, and cycles. The graph has
size $\mu$.

At a nonzero limit ordinal $d$, put $\mu=\mathrm{cf}(d)$. If any $a<d$
satisfies $2^{|a|}\ge\mu$, disjoint copies of the whole $\mu$-sequence
of graphs above fit into $\mathcal P(a)$, since $\mu\cdot\mu=\mu$.
Label the graphs by a strictly increasing cofinal sequence of indices
$j_\xi\ge a$ in $d$. Every carrier lies inside $\mathcal P(j_\xi)$.
With $R$ the union of the disjoint edge sets and $S$ the exact partial
assignment, the graph axiom fails. Therefore $2^{|a|}<\mathrm{cf}(d)$
for every $a<d$. If $\mathrm{cf}(d)<d$, taking $a=\mathrm{cf}(d)$
contradicts Cantor's theorem. Thus $d$ is an initial ordinal, regular
and strong limit.

The axiom excludes zero because its antecedent holds and no comparison
exists. At a successor, put a single empty graph at its last index.
This assignment is cofinal and its sole graph maps to itself, giving
no comparison. At $\omega$ use directed cycles of lengths $2^n$ on
disjoint finite blocks; choose increasing natural indices above their
blocks. A directed $m$-cycle maps to a directed $k$-cycle iff $k$ divides
$m$. This again gives the forbidden comparison pattern. Thus every
witness is uncountable and inaccessible. Wilson's theorem now applies.

## Ordinary consistency and reproducibility

The graph theorem above is a fixed theorem of ZFC and applies inside
each model of the donor's completed search. Its proof uses ordinary
Choice, explicitly included in the new source. The forward proof printer,
the internal converse, and the deduction of the exact Busy Beaver bound
in EFA plus ordinary consistency of ZFC + a Woodin use the same replacements
as [the 480-state proof](wilson-proof.md#ordinary-proofs-and-the-smaller-serial-choice-build).
The decoder and transition checks are executable. The mathematical
calibration is a paper proof resting on the cited theorems and the donor
analysis.

Run `build_cofinal.py` with environment variable `WOODIN_GUARD=powerset`
and the cached build mode. Run `check_cofinal.py` for the independent
table and graph-gadget checks.
