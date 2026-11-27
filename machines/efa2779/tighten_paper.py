from pathlib import Path
p=Path('efa9840.tex');s=p.read_text(encoding='utf-8')
a=s.index('Generalization at an arbitrary named variable must also be handled.')
b=s.index('The grammar admits term instances',a)
s=s[:a]+r'''Here is an explicit context convention for the forward proof map.
For a finite relevant set of named variables, let $\rho(j)$ be the
outer free index assigned to name $j$. Extend it arbitrarily to the
unused names. Define
\[
 \rho\uparrow_i(j)=
 \begin{cases}0&j=i,\\ \rho(j)+1&j\ne i.\end{cases}
\]
Translate a named variable $j$ to $v_{\rho(j)}$, and translate a named
binder $\forall i\,A$ to $\forall\tau_{\rho\uparrow_i}(A)$.
The proof translator has arguments consisting of an ordinary proof
node and its current $\rho$. At modus ponens it translates both
premises with the \emph{same} $\rho$. Their middle formulas therefore
agree literally. At generalization of $i$ it translates the premise
with $\rho\uparrow_i$, then applies the grammar's generalization
clause. Its output is precisely the required translated conclusion.
The context need not identify source name $i$ with the old free
index zero. At a universal-instantiation node, free-for substitution
satisfies the structural identity
\[
 \tau_\rho(A[t/i])=
 \operatorname{ActF}\bigl(\operatorname{Plug}(\tau_\rho(t)),
                  \tau_{\rho\uparrow_i}(A)\bigr).
\]
This notation denotes the uniquely determined output of the action.
The proof is induction on $A$, using \code{Under} at each binder;
the free-for hypothesis is exactly what excludes capture. The
quantifier-distribution and induction nodes satisfy the analogous
shift and \code{Keep} identities. The arithmetic leaves are permitted
term instances. Thus each input proof-node case has a specified
output constructor and auxiliary syntax derivations. No admissibility
of arbitrary target renaming is being assumed without a construction.

For the reverse map, carry an injective assignment $\nu$ from the
finitely occurring free indices to named variables. At a generalization
node choose a name $z$ outside its finite relevant support, translate
the premise with $\nu'(0)=z$, $\nu'(i+1)=\nu(i)$, and generalize $z$.
At modus ponens use the same $\nu$ and canonical binder-renaming
convention in both children. Internal binders are always fresh for
the rendered terms. Because removing a binder can change those
canonical fresh names, action output formulas can differ by alpha
conversion from the literal named substitution output. The following
explicit Hilbert templates supply that conversion.

If $y$ is fresh for $A$ and $x\ne y$, put $B=A[y/x]$. The four rows
\[
\begin{array}{ll}
1.&\forall x A\to B \quad(\mathrm{UI}),\\
2.&\forall y(\forall x A\to B)\quad(\mathrm{GEN}_y),\\
3.&\forall y(\forall x A\to B)\to
        (\forall x A\to\forall y B)\quad(\mathrm{Dist}),\\
4.&\forall x A\to\forall y B\quad(\mathrm{MP})
\end{array}
\]
are valid because $y$ is not free in $\forall x A$. Interchanging the
two quantified formulas gives the converse: instantiate $y$ with $x$,
generalize $x$, and apply distribution, noting that $x$ is not free
in $\forall y B$. Freshness makes both substitutions free-for.

For completeness, the needed congruence operations have finite proof
algorithms too. From proofs of $X\to Y$ and $Y\to Z$, apply $K$ to
the second proof to get $X\to(Y\to Z)$, then $S$ and two modus
ponens steps to obtain $X\to Z$. Implication congruence is obtained
by this composition under the temporary hypothesis $X\to Y$, and
then the elementary deduction algorithm. That algorithm replaces a
row $Q$ already proved without the hypothesis $H$ by $H\to Q$ using
$K$; replaces $H$ by the five-row $K,K,S,\mathrm{MP},\mathrm{MP}$
proof of $H\to H$; and translates each modus ponens with $S$ and
two modus ponens steps. It is applied here only to propositional
sequences, with no generalization under an undischarged assumption.
For universal congruence, compose $\forall x X\to X$ with a proved
$X\to Y$, generalize $x$, and distribute with antecedent
$\forall x X$ to derive $\forall x X\to\forall x Y$.
Apply the converse construction as well. Structural recursion on a
formula, using these operations and the displayed binder-renaming
rows, prints alpha-equivalence implications in both directions.
Composition corrects the literal outputs of instantiation, Leibniz,
and induction templates. The number of rows at each congruence step
is bounded by a fixed constant times the current printed strings.

''' +s[b:]
a=s.index('The grammar admits term instances')
b=s.index('Here are uniform bounds.',a)
s=s[:a]+r'''The grammar admits term instances of the nine arithmetic formulas,
whereas the frozen checker lists fixed open variable instances.
Here is their ordinary proof map. First alpha-rename the order axiom's
existential witness, if present, to a name $w$ fresh for the desired
terms. Using generalization and universal instantiation, rename its
at most two free names to distinct fresh names $a,b$, outside the
free names of those terms and distinct from $w$. Universally close
$a,b$, then instantiate the outer binder followed by the inner one.
All substitutions are free-for by the chosen freshness. The resulting
formula is the desired term instance, with the order witness renamed
back to the chosen canonical fresh name if needed. For one-variable
axioms the same construction uses only $a$. Conversely every fixed
open axiom is immediately a grammar term instance. Induction is stable
under these capture-avoiding changes of names and binder rendering.
This is an explicit syntactic proof map, not an appeal to arithmetic
conservativity or model existence.

''' +s[b:]
s=s.replace('current strings, and there are at most $p+1$ stages after unfolding\nand carrying environments.', 'current strings. Along any unfolded branch there are at most\n$p+1$ input-proof stages. The number of branches is separately bounded\nby $2^{p+1}$; it is not being identified with branch depth.')
s=s.replace('node rom/verify-semantics.mjs\npython verify_baseline.py','node rom/verify-semantics.mjs\nnode rom/verify-mutations.mjs\npython verify_baseline.py')
s=s.replace('The first four commands reconstruct and check the direct machine.','The first five commands reconstruct and check the direct machine.')
s=s.replace('The record decoder also rejects a bit mutation. These are targeted','The record decoder also rejects a bit mutation. The compiler checks\nalso reject a flipped binary output bit, a premature halt, a reversed\nquotient move, an early body entry and a changed initial ROM bit;\nthe loader mutations use this table\'s actual block width 16.\nThese are targeted')
s=s.replace('All load-bearing claims and computations',r'''The complete 61-clause list appears in Appendix A. All load-bearing claims and computations''')
s=s.replace('\\end{document}',r'''\appendix
\section{Complete finite clause list}
Here $O$ is the raw tree leaf and $i^+=P(O,i)$ is a unary-index
successor; arithmetic zero is written $0$, and $v_i$ is an arithmetic
variable. $\operatorname{ShiftT}$ increments every term variable
index. All premises above a bar are required, in their displayed
left-to-right order. A bar with no premises is an axiom of the grammar.
The names and order match \code{rules.py} and the ROM records exactly.
\input{clauses.tex}
\end{document}''')
p.write_text(s,encoding='utf-8')