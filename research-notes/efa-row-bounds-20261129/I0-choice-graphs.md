# Two shorter presentations of marked dependent choice

These sentences can be inserted in the transitive-marker I0 theory. In ZF, for an infinite set \(a\), each is equivalent to the conjunction that \(a\) is well-orderable and that \(\nu\)-dependent choice holds, where \(\nu=|a|\). Dependent choice at a limit ordinal here permits a choice after *each entire earlier history*, also at limit stages. The host theory throughout is ordinary ZF.

## The family of sets used by the smallest table

For every set \(G\) of sets there is a set \(C\) such that

1. for every \(u,v\in C\), including \(u=v\), some \(w\in G\) contains both;
2. for every \(w\in G\) containing \(C\) as a subset, \(a\cap\bigcup w\subseteq\bigcup C\).

A marker belongs to a vertex \(x\), and \(x\) belongs to a member \(w\) of \(G\). Keeping these two membership steps separate is necessary.

**Forward.** Fix a well-order of \(a\) of type \(\nu\). If no \(C\) works, start with the empty set. For every set \(C\) satisfying the first condition there are \(w\in G\), \(x\in w\), and \(i\in a\cap x\) with \(C\subseteq w\) and \(i\notin\bigcup C\). Among possible indices \(i\) choose the least, and select a witnessing \(x\). Adding \(x\) preserves the first condition, since \(w\) witnesses all the new pair tests. The union of the earlier choices still satisfies that condition at each limit stage. The set of attainable fresh indices can only shrink as \(C\) grows, and the chosen index disappears. Dependent choice therefore constructs a run of length \(\nu\) with strictly increasing selected indices. Its union still satisfies the pair tests. An attainable index there would be strictly above all \(\nu\) previous indices in the order of type \(\nu\), which is impossible. All choices of vertices take place in the set \(\bigcup G\).

**Reverse, well-ordering.** Use all injective ordinal histories \(g\) into \(a\) of length below its Hartogs ordinal. Represent \(g\) by a vertex \(v_g=\operatorname{ran}(g)\cup\{\langle a,g\rangle\}\). The tag has rank above the rank of \(a\), so the marks of \(v_g\) are precisely its range, and distinct histories have distinct vertices. For each possible history \(h\), let \(w_h\) be the vertices of all its initial segments including itself, and take \(G=\{w_h:h\text{ a history}\}\). The repeated-vertex test excludes spurious vertices. The other pair tests force the decoded histories to form one chain of end extensions. Their union is an injection \(g_*\). If it misses \(i\in a\), its extension \(h\) by \(i\) is still shorter than the Hartogs ordinal because it injects into \(a\). Then \(C\subseteq w_h\), but \(i\in v_h\) is a mark absent from \(\bigcup C\). Thus \(g_*\) well-orders \(a\).

**Reverse, dependent choice.** Fix a bijection \(e:\nu\to a\). For a supplied serial history problem on a set, take valid histories of length below \(\nu\), now using \(e[\operatorname{dom}(g)]\) in place of the range in \(v_g\). Use the same sets \(w_h\). A compatible chain whose union has length below \(\nu\) admits a valid one-step extension \(h\). Its domain contributes a fresh marker, contradicting the second condition. A chain of length cofinal in \(\nu\) gives the required run. The argument uses neither a simultaneous choice of extensions nor regularity of \(\nu\).

## Directed-graph version

For every graph \(g\), choose a set \(C\) such that each \(u,v\in C\) satisfy \(u\to v\) or \(v\to u\). Every looped vertex \(x\) receiving an edge from every member of \(C\) has all its \(a\)-markers already represented in \(C\). The markers of \(x\) can be either its members in \(a\) or the elements of \(a\) having an edge to \(x\). The code also tests equivalent versions with edge direction reversed throughout. The diagonal pair test ensures all members of \(C\) are looped vertices of the supplied set graph.

The least-attainable-index recursion works because a fresh looped common successor can be added to the directed clique. In the converse let the looped vertices be histories, with edges representing reflexive end extension. For the set-membership marking use the tagged vertices above. For edge marking take vertices to be the high-rank tags alone and add an edge from each required marker to its vertex. Marker points then have no loops and cannot enter \(C\). The end-extension and fresh-mark arguments are unchanged.

## Using membership to order the histories

There is a third version using membership itself as the edge relation. For every set \(G\), take \(C\subseteq G\) whose distinct elements are pairwise comparable by membership. Require \(a\cap x\subseteq\bigcup C\) for each \(x\in G\) with \(C\subseteq x\). The same least-attainable-mark recursion works. Every earlier chosen vertex belongs to a new \(x\), so appending \(x\) preserves comparability, and a union of successive partial choices preserves it at limits.

For the converse use the two sets of histories from the family-of-sets construction. Choose an ordinal \(\eta\) above the ranks of the history set and of \(a\). Recursively represent history \(h\) by the set containing its marks, its tag \(\langle\eta,h\rangle\), and \(v_g\) for every proper initial segment \(g\) of \(h\). Mark elements have rank less than \(\eta\), every tag has rank \(\eta+2\), and every vertex has greater rank. Thus the tag recovers \(h\) uniquely, \(v_g\in v_h\) means precisely that \(g\) is a proper initial segment of \(h\), and \(v_h\cap a\) gives precisely the marks. Take \(G\) to be the set of vertices. An incomplete union extends by one step to a vertex \(x\) containing every member of \(C\) and carrying a fresh mark. This proves well-orderability and dependent choice as above. The smallest table in the 24 tested layouts has 496 states. [Source](i0-native/membership_choice.py) · [Receipt](i0-native/membership-choice/receipt.json)

## Recovering the full binary relation from the double powerset

There is also a shorter seed for the elementarity calculation. Require \(D\in F\) as well as a representative of membership \(E\), where \(D=\mathcal P^2(a)\). The trace of \(D\) as a relation is exactly the square \(L=a\times a\), since \(\langle x,y\rangle\in\mathcal P^2(a)\) iff both \(x\) and \(y\) are in \(a\).

With the [relation operation](I0-relational.md) \(G(R,S,T)=\neg((R^\smile;S)\cap T)\), let \(C_0=G(E,E,E)\). The row of \(C_0\) at the empty set is full. Thus \(G(C_0,C_0,T)\) complements any represented trace \(T\). Now \(G(L,\neg L,L)=D^2\), because if \(x,y\in a\), every \(z\) with \(L(z,x)\) also satisfies \(L(z,y)\). This recovers the original seeds. For the forward interpretation the trace \(a^2\) is preserved by the elementary map: \(a\) is parameter-free definable over \(D\) as the union of its unique largest member under inclusion. Include \(D\) itself as a representative when taking the finite-term closure. Only the traces matter in the closure conditions.

[Generator](i0-native/graph_choice.py) · [Family-of-sets table](i0-native/hyper-choice/candidate.tm) · [Verification receipt](i0-native/hyper-choice/receipt.json)

