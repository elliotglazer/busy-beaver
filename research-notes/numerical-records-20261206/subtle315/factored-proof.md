# Two-witness Friedman sources

Both machines run the I0-451 native first-order proof search with a replacement EXTRA slot. The slot clears registers 4 and 5, pushes truth, and prints one sentence. Outside the exceptional set \(E\), each sentence requires a transitive \(B\) to contain two witnesses to the chain condition below. Nontransitivity supplies \(x\in B\) and \(y\in x\setminus B\). This lets us share both quantifiers across the disjunction.

\[
 B\in E\ \lor\
 \exists x\in B\ \exists y\,
 [\ (y\in x\land y\notin B)\ \lor\ (y\in B\land \text{chain condition}(x,y))\ ].
\]

The two witnesses can enumerate a strict inclusion in either orientation. The compiler also tries using \(v\subseteq w\land\exists u\in w\ (u\notin v)\) for strict inclusion. Set extensionality validates this replacement. The state counts include the complete binary machine.

## One subtle cardinal

The smaller endpoint \(v\) and larger endpoint \(w\) must satisfy \(v\subsetneq w\) and \(\exists p\in v\ \exists q\in p\). Prefix the displayed formula by \(\exists E\,\forall B\). In ZFC, the witness condition says that the rank of \(v\) is at least two. Its failure means that \(v\) is either empty or the singleton of the empty set. Inclusion transfers the rank bound to \(w\).

If a subtle cardinal exists, Friedman's Proposition 4.2 supplies \(E\) such that every transitive \(B\notin E\) contains a four-element strict inclusion chain. The third and fourth members of that chain satisfy the new predicate. Conversely, choose a cardinal \(\lambda\) above the cardinality of the transitive closure of \(E\). Every transitive set of cardinality \(\lambda\) lies outside \(E\), hence contains a two-element chain disjoint from the empty set and its singleton. Corollary 2.6(iii) gives a subtle cardinal at most \(\lambda\). [Friedman, Corollary 2.6 and Theorem 4.4](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/PrimitiveIndResults071302-189vmn0.pdf#page=9)

## The foundation-free donor and scope of the certificate

The proof in FOUNDATION-FREE.md constructs the internally ranked core and then its constructible universe \(L\) in the donor theory. For the single-cardinal formula, bound the constructible stages of the members of \(E\cap L\) by Replacement. A sufficiently high constructible hierarchy stage serves as the exceptional set in \(L\). For any transitive constructible \(B\) beyond that bound, the ambient witnesses \(v,w\in B\), \(p\in v\), and \(q\in p\) all belong to \(L\). Their inclusions, inequalities and memberships are absolute. For the class formula do this for each \(A\in L\), using its ambient exceptional \(E\). The bound can depend on \(A\). The single-endpoint predicate transfers to \(L\), where the power-set argument above recovers Proposition 4.3. These are interpretations internal to each model and do not assume its external well-foundedness.

Consequently the proofs for the two original tables in AUDIT-328.md transfer, with these source substitutions, to the new tables. For either ordinary target \(T\), the finite source and interpreter checks give the EFA implication from halting to inconsistency of \(T\). The interpretation in the other direction, carried out in \(T\), gives nonhalting implies ordinary \(\operatorname{Con}(T)\). With the same arithmetization conventions, \(\mathrm{EFA}+\operatorname{Con}(T)\) proves that \(T\) proves no numerical Busy Beaver value at the corresponding count. These are paper deductions using the donor contracts.

The program factored_search.py independently checks de Bruijn indices against a separately written formula, then invokes the donor's formula replay, symbolic branch coverage and exact 127-frame startup checks. The routine sat_quotient.py first discards incompatible pairs by output mismatch and successor mismatch. A Boolean for each surviving pair says whether its states have the same image. Transitivity and successor clauses enforce a quotient. Counting the states which have some identified smaller state gives precisely its number of classes. For each satisfying assignment we reconstruct a physical table and check every covered transition. An unsatisfiable smaller bound applies only to state identification on that fixed partial transition graph.

| Ordinary target above ZFC | States | Source flag and physical layout | Emitter operations | SAT check on the covered graph | Literal table |
| --- | ---: | --- | ---: | --- | --- |
| One subtle cardinal | 315 | 35, layout-38 | 90 | 315 SAT, 314 UNSAT | [315 states](machine.tm) |

The SAT model for one subtle cardinal produced the same bytes as the independently computed greedy quotient. The 315-state receipt gives its SHA-256 digest, coverage and solver results.
