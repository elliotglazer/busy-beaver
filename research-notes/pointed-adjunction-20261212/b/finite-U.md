# The finite target of a supplied halting trace

Let $U$ be the finite first-order theory in the relational language of equality and membership with axioms

$$
 (\exists u)(\forall t)\ t\notin u,\qquad
 (\forall u,p)(\exists v)(\forall t)
  \big(t\in v\leftrightarrow(t\in u\vee t=p)\big),\qquad
 (\forall t)\ t\notin t.
$$

In the three-scheme machine, read $0$ as truth, $1,2$ as contradiction, $I$ as implication, $Q$ as universal closure in the indicated variable and $M$ as negative membership. The two unchanged logical leaves require just logic, including the absence of its own label in a formula. For $G$, handle $d=c$ by identity. Otherwise assume $D,\neg C$ at the saved row $p$. Take $u$ to be the old object if $h\ne d$, an empty object otherwise. Under every $d$ assignment $x$ is precisely $v_d\notin u$ by the third axiom. The index conditions give $x\to[c]x$. Split on $r$ at the saved point. Choose $v=u$ if true and choose the adjunction to $u$ of the saved point otherwise. The formula $r=[c]H$ is independent of the output assignment. At that assignment the point gives $y\to r$ and hence $y\to H$. Over all rows we have $z$, $y\to x$ and $x\to(r\to y)$. The last implication uses equality substitution for the *actual* formula $r$ at a row equal to $p$. This yields every gate whose matrix and point pass the corresponding forward truth-table checks in [the checker](check_three.py). At the saved row $C$ remains false after the output assignment. The universal clause in $G$ has thus been refuted as required. The same three axioms supply the pointed-adjunction proof for the [187 table](B187.md).

Each use of equality substitution at a composite formula may be printed by a recursion through that printed formula. Under a quantifier freshen first. Factors external to the changed subformula are copied as strings, and each child is visited a constant number of polarities using earlier-line references. Alternatively use one equivalence derivation per subformula and project either direction. A polynomial bound on output length in the printed formula size suffices. This rule requires no induction axiom in $U$. Every use of excluded middle is a logical instance. All ordinary induction over arrays in the register extraction belongs to the *metatheory*.

There are two ways to interpret $U$ in Q.

* Write $\mathrm{AS}$ for the first two axioms of $U$, and $\mathrm{AS}_i$ for $U$. As in the [three-scheme proof](../calculus-syntax/proof.md), use the domain
$$
 D(x)\equiv x\notin x\ \land\ \forall u\,(u\in x\to u\notin u)
$$
in $\mathrm{AS}$, leaving membership and equality unchanged. Empty qualifies. Given $D(a),D(p)$ take any ordinary adjunction witness $b$ for $a,p$. Every member of $b$ is irreflexive since it belongs to $a$ or equals $p$. If $b\in b$, that very fact would force $b\notin b$. Hence $D(b)$. Restricting the universal variable to $D$ preserves exact adjunction. This interprets $\mathrm{AS}_i$ in $\mathrm{AS}$. Compose with [Damnjanović §§9, 12–13](https://arxiv.org/pdf/1707.03531#page=50) for the interpretation of $\mathrm{AS}$ in Q.
* The [spine interpretation](B187.md#an-incidence-relation-on-all-numbers) supplies three fixed B proofs of these axioms. By [Ferreira and Ferreira, Theorem 3, p. 16](https://webpages.ciencias.ulisboa.pt/~fjferreira/RobinsonQ.pdf#page=16), B is interpretable in Q.

Either composition gives one fixed interpretation of $U$ in Q and a fixed finite list of Q derivations for the three axioms and the interpretation laws. For a domain and equivalence relation in the interpretation include their nonemptiness, equivalence and binary congruence laws. No appeal to a uniformly recognized family of B induction instances is needed.

Translate an ordinary relational proof of $U$ with shared earlier lines by the fixed interpretation. Relativize each quantifier, carry the domain conditions of the free variable list, use the fixed translated axiom proofs and congruences, and preserve detachment and cuts. Quantifier rules require fresh bound variables and the domain assumptions, which may be discharged on closing the line. In a relational presentation, the witness terms for ordinary logical instantiation can be taken to be variables. The interpretation replaces each atomic occurrence by a fixed template and adds fixed guards at quantifiers, so a line grows polynomially in its flat size with the variable names and domain lists. Variable substitutions and equality inferences can be verified by the same structural comparison as above. The resulting derivation of contradiction in Q has polynomial size in the input proof. The [general finite-interpretation observation, p. 4](https://webpages.ciencias.ulisboa.pt/~fjferreira/RobinsonQ.pdf#page=4) is a second route to the same step.

Consequently, with the [supplied-rectangle bounds](three-leaf-resources.md), we get $B\vdash (H\to\mathrm{Ref}(U))\land(\mathrm{Ref}(U)\to\mathrm{Ref}(Q))$, where each $\mathrm{Ref}$ is the existence of an ordinary refutation. Combining with an elementary reverse reduction gives $\mathrm{EFA}\vdash H\leftrightarrow\mathrm{Ref}(Q)$. The latter statement is conditional on the ordinary Q-to-native compiler and its implementation by the literal table. It does not equate the ordinary Q and EFA consistency sentences in EFA.
