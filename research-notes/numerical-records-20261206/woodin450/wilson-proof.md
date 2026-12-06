# A directed-graph Woodin machine

The 480-state table has 960
binary transitions. Its start state is 0 on a two-way blank tape. State
480 is the separate halt. SHA-256
`8400c0bb79570a5896bcfa543fd0d87a964541574605d1069a3e74752776ec74`.
The native source uses Chang's 451-state proof search.
The new fixed formula includes Choice. It keeps the donor's Foundation leaf.

## The theorem used

Wilson's Corollary 1.7(2) is a theorem of ZFC about an **inaccessible**
ordinal $d$. It says that $d$ is Woodin iff there is no $d$-long sequence
of directed graphs, each with fewer than $d$ vertices, for which a graph
homomorphism from index $i$ to index $j$ exists exactly when $j\le i$.
The sequence is any set sequence in the universe. It need not be
definable over $V_d$ or itself belong to $V_d$. The theorem permits many
backward homomorphisms. [Wilson, Corollary 1.7, p. 4](https://arxiv.org/pdf/1907.00284#page=4)

## The ordinal bound

For each $a\in d$ and each binary relation $f$ the sentence requires a
$b\in d$ such that whenever $s\subseteq a$ and the $f$-row at $s$ meets
$d$, that row already meets $b$. The witnesses $b$ are ordinals, and the
source requires $d$ to be an ordinal.

For inaccessible $d$, take the least value in each nonempty row. There
are at most $2^{|a|}<d$ of them, so regularity gives a strict common
upper bound below $d$. Conversely a function from $\mathcal P(a)$
with cofinal range in $d$ would violate the written condition. Under
Choice this implies $|\mathcal P(a)|<\operatorname{cf}(d)$ for all
$a<d$ whenever $d$ is an infinite limit. Taking $a=\operatorname{cf}(d)$
if that ordinal is below $d$ shows $d$ must be regular and an initial
ordinal. The same inequality makes it strong limit. No successor $d$
satisfies the condition: take a row with sole value the last element of $d$.

The graph clause excludes $d=0$, since a sequence with empty domain
vacuously has carriers at every index but produces no comparison pair.
It excludes $d=\omega$ by taking a directed cycle on $2^i$ vertices at
each index $i<\omega$. Any graph homomorphism walks forward a single edge
at each step, so a cycle of length $m$ maps to a cycle of length $n$
exactly when $n$ divides $m$. The cycles can have disjoint bounded finite
carriers in $\omega$. Thus any $d$ satisfying the combined sentence is
uncountable and strongly inaccessible.

## The graph coding

The input consists of one set relation $R$ of directed edges and one set
relation $S$ from indices to vertex sets. A legal choice at $i$ is any $g$
such that $(i,g)\in S$ and $g\subseteq b$ for some ordinal $b<d$.
The axiom applies when every index has a legal choice. A chosen carrier
$g$ denotes the induced graph with vertex set $g$ and edges
$R\cap(g\times g)$. In the code each ordered pair uses the donor's
Kuratowski-pair membership macro.

For two chosen carriers, the Hom formula asks for a relation with at least
one target value in $h$ at every vertex of $g$. Its edges preserve $R$
for every pair of related domain and target vertices. A genuine graph
map satisfies this test with its exact function graph. Conversely, Choice
selects one output in $h$ per vertex of $g$ from a witnessing relation,
and edge preservation gives a graph homomorphism. This covers empty
carriers, loops, and graphs with isolated vertices.

The conclusion asks for $i,j,g,h$ with $(i,g),(j,h)\in S$ at which the
Hom truth value differs from $i\notin j$. If Wilson's assertion holds,
Choice first selects legal carriers at every index. Each has size below
$d$, so Wilson supplies the required failure of the equivalence. The
conclusion can then use those specific carriers. In the other direction,
start with a prohibited sequence of small graphs. Using Choice, relabel
their vertices on disjoint bounded ordinal blocks below $d$. At index
$i<d$, fewer than $d$ earlier blocks of size below $d$ have been used;
regularity leaves a bounded block for the next graph. Empty graphs
may all use the empty block. Use the union of the transported edge
relations for $R$ and the exact assignment of blocks for $S$. The
conclusion now fails. In particular, permitting extra values of $S$
in the general formula does not change the property.

## Verification scope

The receipt checks the printed
formula against its independent de Bruijn decoding, 586 physical decoder
contexts, and 127 matching bootstrap frames. The compiler verified the
covered transition rows under the state quotient. ZFC proves the two
fixed implications between the new axiom and Woodinness by the preceding
argument and Wilson's theorem. In ordinary first-order proof translations
they replace uses of the extra axiom by fixed derivations and preserve cuts.
The remainder of the halting calibration uses the donor's proof printer
and enumeration argument. The graph argument has a paper audit here;
this directory contains no independent kernel check of the new theorem.

Set `WILSON_PRESENTATION=minimum` and `WILSON_CHOICE=serial` and run `python -B build_wilson.py`. Run `python -B check_wilson.py` to replay the independent shape/hash check and the Hom/function comparison on 361 finite graph pairs.

## Ordinary proofs and the smaller serial-Choice build

The 480-state build uses the same set-theoretic argument as the
491-state predecessor.
For each family $a$ it asks for one
relation $f$ such that for every $x\in a$ and every dummy member of $x$
there is a $y\in x$ with $(x,y)\in f$ and every $f$-value at $x$ equals
$y$. This is Choice, including families with empty members. The graph
comparison is printed as $\mathrm{Hom}(g,h)\leftrightarrow i\in j$, which
expresses precisely a failure of the descending homomorphism pattern.
The ordinal bound now uses the equivalent clause that each $t\in d$ with
$(s,t)\in f$ yields an $f$-value at $s$ below $b$. Both rewrites preserve
all quantifiers over sets.

Write $T$ for ordinary first-order ZFC plus one Woodin cardinal. The
[donor's proof-printer argument](https://github.com/elliotglazer/busy-beaver/blob/c284f70945681f51bd42ba4b390acf6010967262/research-notes/efa-row-bounds-20261129/Berkeley.md)
reads a supplied first-halting rectangle, assigns ordinary proof-line
numbers at command boundaries, and prints a contradiction using
Foundation. For the replacement EXTRA, append at that leaf the fixed
$T$-proof of the new sentence described above. Each replacement has
constant size, independent of the trace length; all other ordinary
rules and the donor's elementary bound on their printing remain
applicable. On that paper argument EFA proves that a halt implies an
ordinary $T$-refutation.

In the other direction work inside $T$. If the associated table does
not halt, the complete search and Henkin construction from the donor give
a coded model of the ordinary ZF schemes, Foundation, and the new EXTRA
axiom. The model satisfies Choice by the explicit EXTRA conjunct. Wilson's
Corollary 1.7 and the axiom equivalence above are fixed theorems of ZFC;
the internal set structure therefore satisfies the ordinary Woodin
sentence, with its own sets as graph-sequence and function witnesses.
Internal soundness for the supplied proof gives $\mathrm{Con}(T)$.
This direction uses the donor's uniform enumeration and extraction of
all internally coded Separation and Replacement instances, with a change
only to the fixed EXTRA leaf. It yields the fixed $T$-proof of
$\neg\mathrm{Halt}\to\mathrm{Con}(T)$ needed in EFA. In
$\mathrm{EFA}+\mathrm{Con}(T)$ the forward printer gives nonhalting.
Given an ordinary $T$-proof of an exact Busy Beaver numeral bound, append
the finite execution prefix through that numeral and the fixed implication
to yield a $T$-proof of $\mathrm{Con}(T)$. Formalized second
incompleteness rules that out. This argument requires either the donor
proofs or their cited paper transfers; the replacement table has not
been independently formalized.
