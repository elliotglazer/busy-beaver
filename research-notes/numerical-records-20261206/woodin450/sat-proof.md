# Removing the ordinal predicate from the Woodin machine

The best table has **450 states** and 900 binary transitions. Its SHA-256
is `5b99b7268c54334a89125f6d2bd254b4e2cf9dd6fea8cd2ed1f10f9928bb974d`.
The new source and decoder layout gave 452 states. Exact SAT quotienting
saved the last two on that same layout.

The source takes a set $d$ as witness. Define
$u\prec v$ by $u\in v$ and $u\subseteq v$. This relation is irreflexive
by Foundation. If $u\prec v\prec w$, then $u\in v\subseteq w$ and
$u\subseteq v\subseteq w$, so $u\prec w$.

Use the graph axiom from [the 457-state proof](cofinal-proof.md) with one change
in its hypothesis. Given arbitrary $R,S$, require that for every $i\in d$
there is an index $j\in d$ with $j\not\prec i$ and an assigned carrier
$g\subseteq\mathcal P(j)$. The conclusion still asks for assigned
carriers at $i,j$ such that $\operatorname{Hom}_R(g,h)\leftrightarrow i\in j$.
Ordinary set Choice is a separate conjunct.

On an ordinal, $\prec$ agrees with membership. A Woodin cardinal
therefore supplies a witness to this sentence. For the converse, take
any witness $d$ and use Choice to well-order it. Starting with the empty
chain, append the first element of $d$ which is a strict $\prec$-upper
bound of the entire chain. Stop when no such element exists. This process
stops before the Hartogs ordinal of $d$. Write its result as
$(c_\xi : \xi<\lambda)$. Every earlier member is both an element and
a subset of every later one. The chain has no common strict upper bound
in $d$. Each cofinal subsequence also has none by transitivity of $\prec$.
Thus an assignment **on that subsequence alone** satisfies the written
cofinality hypothesis whenever its carriers meet the power-set bound.

If $d$ is empty, the empty assignment contradicts the graph axiom.
If $\lambda$ ends in a last element, assign the empty graph only there.
It maps to itself, so this cofinal assignment supplies no comparison.
For $\lambda=\omega$, the increasing finite directed cycles in the
previous proof can use disjoint blocks of earlier chain members,
with each carrier indexed late enough to meet its bound.

Suppose $\lambda$ is a limit and put $\mu=\operatorname{cf}(\lambda)$.
For $a<\lambda$, write $A=\{c_\xi:\xi<a\}$. Then $A\subseteq c_j$
for each $j\ge a$. If $2^{|a|}\ge\mu$, the descending sequence of $\mu$
rigidly labelled graphs constructed in [the 457-state proof](cofinal-proof.md)
fits on disjoint subsets of $\mathcal P(A)$. Assign them to a cofinal
subsequence of indices above $a$. Their comparison relation contradicts
the graph axiom. Therefore $2^{|a|}<\mathrm{cf}(\lambda)$ for all
$a<\lambda$, and $\lambda$ is a regular strong-limit initial ordinal.
The earlier small cases make it uncountable.

If Wilson's forbidden $\lambda$-sequence of small graphs existed,
each graph could be relabelled on a disjoint block of chain members.
Regularity lets us choose strictly increasing cofinal indexing positions
past the ends of their blocks. Every earlier chain member is a subset of
the chosen index, as required for the carrier bound. The source comparison
$c_\xi\in c_\eta$ now holds exactly when $\xi<\eta$, by Foundation.
This sequence again contradicts the axiom. Wilson's local theorem gives a
Woodin cardinal. [Wilson, Corollary 1.7(2)](https://arxiv.org/pdf/1907.00284#page=4)

Both implications are fixed theorems of ZFC. They replace the corresponding
implications in [the ordinary-consistency calibration](wilson-proof.md#ordinary-proofs-and-the-smaller-serial-choice-build).
The first-order proof search and ordinary Choice conjunct remain as in the donor
argument. The proof of the new set-theoretic equivalence is on paper.

## SAT search

The decoder solver builds a CNF set-cover problem at
each dependency height. Each admissible physical left/right action pair
covers the contexts certified by the donor simulator. A satisfying
assignment chooses at most the specified number of physical controls to
cover all contexts. Synthesis tries increasing bounds from the counting
lower bound. The existing independent simulator rechecks every resulting
physical arm and bootstrap frame.

The quotient solver then computes all state pairs that
can still agree on physical writes, motions and successor pairs. It gives
each surviving pair an equality variable and imposes transitivity and
equality of the required successors. A state begins a class precisely if
no smaller state is identified with it. CaDiCaL minimizes the number of
classes. For each model the verifier checks each covered transition against
the resulting concrete table. The optimality certificate applies to this
fixed partial transition specification.

For example, layout 2 of the ordinal-free formula gave 452 states under
greedy quotienting. CaDiCaL reduced this to 450, with 19 possible
state-pair variables and 99 base clauses before the cardinality bound.
The search log and receipt
identify the best resulting [table](machine.tm).
Set `WOODIN_SOURCE=relation`, `WOODIN_SAT=1`, `WOODIN_CADICAL=1`,
`WOODIN_LAYOUT=1`, and `WOODIN_EXACT=1`. Pass the receipt's layout name
to `python -B build_sat.py`.
The solver uses the installed Python-SAT CaDiCaL 1.9.5 backend.
Set `WOODIN_SOLVER_PATH` to use a separate local Python-SAT directory.
Running `python -B check_sat.py` checks the hash, rows, finite graph tests
and chain construction on all 65,536 subsets of $V_4$.
