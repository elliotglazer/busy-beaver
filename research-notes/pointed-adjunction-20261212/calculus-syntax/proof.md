# A three-scheme calculus for adjunctive set theory

The construction changes only the guarded matrix in [PA141](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210/DIRECT.md). Its reversal uses a separate movable control for **each** object variable alongside the two masked probes of [the PA141 proof](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/PA141-probes.md). The first controlled operation is an exact copy. The second appends at most the distinguished point in the forward implementation. This avoids comprehension on arbitrary formulas.

## The two proof transfers

Let $N$ assert existence of a native derivation of numeral 1. For ordinary first-order proof codes with unrestricted cuts the paper conclusions are

$$
\mathrm{EFA}\vdash
 N\longleftrightarrow\mathrm{Ref}(Q).
$$

The native-to-ordinary implication has a polynomial-bit packet version in $\mathrm{B}=I\Delta_0+\Omega_1$. The ordinary-to-native implication has fixed-height elementary growth, enough on an appropriate cut for the B argument. For the [147-state table](../efa/release147/machine.tm), see the [postfix word](../efa/release147/formula.txt) and the [two scheduler bounds](../b/three-leaf-resources.md). With the implementation checks these give, for the existence $H_{147}$ of a full first-halting rectangle,

$$
\mathrm{EFA}\vdash H_{147}\leftrightarrow\mathrm{Ref}(Q),\qquad
\mathrm{B}\vdash H_{147}\to\mathrm{Ref}(Q).
$$

The numerical B conclusion uses the [shortened-cut argument](../b/B187.md#a-transfer-lemma-independent-of-the-machine). The [replay instructions](README.md) distinguish the tested proof instances from the paper reasoning on all input proofs. No equivalence in EFA of $N$ to ordinary inconsistency of EFA is asserted.

## The literal rules

Write $K(a,b)=(a+b)(a+b+1)/2+b$. The constructors are

$$
I(a,b)=3K(b,a)+3,\qquad
Q(i,a)=3K(i,a)+4,\qquad
M(i,d)=3K(d,i)+5 .
$$

The notation $A\to B$ and $[i]A$ means $I(A,B)$ and $Q(i,A)$ respectively. $M$ means **negative** incidence. Label names are natural numbers. Uppercase $H,C,D$ refer to formulas numbered $h,c,d$. In particular using $c$ in formula position is the same as using $C$. Each constructor is strictly above both children, with residues separating all three constructors. Start from 0. Detach $B$ from $A$ and $A\to B$, and generalize a theorem $A$ to $[i]A$ for any label $i$. The three leaves are

$$
\begin{aligned}
O &= ((C\to J)\to D)\to((D\to C)\to(H\to C)),\quad j\le d,\\
B &= [d][c](([d]C\to H)\to H)\to
       (([d][c][d]H\to(H\to C))\to C),\\
G &= ((x\to[c]x)\to[c]([d]L\to((y\to r)\to C)))\to(D\to C),
\qquad c\ne h .
\end{aligned}
$$

Only the last leaf changes. Write

$$
x=M(h,d),\quad y=M(c,d),\quad r=[c]H,\quad z=M(d,d).
$$

For the **147-state** word the point is $y\to r$ and the matrix is

$$
L=((y\to x)\to(((z\to x)\to y)\to C))\to((x\to r)\to C).
$$

With $C$ true this is automatic. With $C$ false it says

$$
((y\to x)\land ((z\to x)\to y))\ \lor\ (x\land\neg r).
$$

Both alternatives imply retention $y\to x$ and the upper bound $x\to(r\to y)$. If $x=z$ and $r$ holds, the first alternative must hold and gives $y$. In the ordinary interpretation $z$ is true, so the disjunction reduces exactly to retention and the upper bound. This also covers the 148-state word, which exchanges the two conjuncts in the first alternative. The whole argument therefore uses the 147-state gate without any separate diagonal assumption on the modal proof side.

The first two leaves have no $c\ne h$ test. There is no substitution rule on existing derivations.

## From a native refutation to an ordinary one

Use $\mathrm{AS}_i$, the three ordinary first-order sentences

$$
\exists a\ \forall u\ u\notin a,\qquad
\forall a,p\ \exists b\ \forall u\ (u\in b\leftrightarrow (u\in a\lor u=p)),\qquad
\forall u\ u\notin u.
$$

Decode 0 as truth, 1 and 2 as falsity, implication and boxes as ordinary implication and universal quantification at named variables, and $M(h,d)$ as $v_d\notin v_h$.

The code of a formula never occurs as one of its free labels. The ordered leaf is tautological. For the modal leaf, if $C$ fails, then after arbitrary changes at $d$ and $c$ the original value of $v_d$ can be restored. This makes $C$ false by absence of $c$. The reasoning includes $d=c$. Thus failure of $C$ implies $[d][c]\neg[d]C$. The outer premise yields $[d][c]H$, hence both $H$ and $[d][c][d]H$. This contradicts the other antecedent.

For $G$ the case $d=c$ is tautological. Otherwise suppose $D$ and $\neg C$. Since $c$ differs from $h,d$, the persistence $x\to[c]x$ holds. Save $p=v_d$. Let the old collection be $v_h$ for $h\ne d$ and the empty collection otherwise, because $M(d,d)$ holds identically. Take the output at $c$ equal to the old collection when $r$ at the saved point holds, and to the collection with $p$ adjoined otherwise. The test $r=[c]H$ is independent of the $c$-assignment. The formula $H$ itself need not be independent of $c$. The $c$ witness satisfies $y\to r$ at the saved point. At every $d$ it retains all old members, and any added member is the saved point where $r$ fails. These facts and $z$ imply $L$. Equality substitution in $r$ at a row equal to $p$ uses a fixed proof template traversing the displayed formula. Keep a single equivalence per subformula, with fresh bound names to avoid capture. If $C$ becomes true when changing $d$, the literal $L$ is automatic there as well. At the $c$ witness before changing $d$ the formula $C$ is still false. This contradicts the $c$ box in $G$ and proves the gate.

These are ordinary first-order proof templates, splitting on $r$ by excluded middle. Computing the truth of a decoded formula is unnecessary. Freshen variable names to save the point and output, and use the three fixed axioms. Translate generalization and detachment line by line. No induction or set-existence schema is instantiated at an input formula.

**Eliminating the extra axiom.** Ordinary AS, with only the first two sentences, interprets $\mathrm{AS}_i$ on

$$
T(a)\equiv a\notin a\ \land\ \forall u\,(u\in a\to u\notin u)
$$

with equality and membership unchanged. Empty qualifies. Given $T(a),T(p)$, take an ordinary adjunction witness $b$. Every member of $b$ is irreflexive, since it belongs to $a$ or equals $p$. If $b\in b$, this very statement implies $b\notin b$. Thus $T(b)$, and restricting the test variable to $T$ gives precisely the required axiom. No transitive closure, Foundation or Extensionality is needed. By [Damnjanović §§9, 12–13](https://arxiv.org/pdf/1707.03531#page=50), AS is interpretable in Q. Composing the two fixed interpretations gives a Q refutation from a native one.

**Packet bound.** In a polynomial-bit native packet the decoded tree of a numeral of bit length $b$ has $O(b+1)$ occurrences. Indeed each positive child $u$ has parent at least $3u(u+1)/2$, so each step reduces bit length to at most half the parent length plus one. A fixed small terminal range has bounded depth. The full tree has at most $2^{O(1)+\log_2(b+1)}$ nodes. Binary searches invert the pairing. Local copies of formulas and fixed logical templates therefore have polynomial total bit length even with fresh copies of label names. For each fixed interpretation, replace an atomic occurrence by a fixed formula with its argument names, a quantifier by its fixed guards and a single translated body, and keep the Boolean connectives. Use fixed derivations of the interpreted axioms, domain nonemptiness, closure and congruence. A guarded universal instantiation is ordinary instantiation and detachment under the corresponding domain assumption. A generalization discharges its variable's domain assumption, and detachment takes the union of the free-variable guards. Domain nonemptiness eliminates any guard on a variable absent from the new line. Use shared earlier lines and cuts. The source language is purely relational, so argument substitution is just variable renaming. Thus all these operations and their verification histories still fit polynomially many bits. B can verify the output by bounded induction on the supplied packet. Its derivation predicate must use explicit polynomial-bit proof records, as in the full-history convention.

**Alternative fixed arithmetic interpretation.** In EFA use binary digits, with low bit numbered zero. Setting one given bit uses only a single exponent, addition and division with remainder. In B use a list code with an empty list, polynomial-bit total cons, irreflexive membership and the ordinary cons law. For example parse from left to right after a leading sentinel 1, recording a member from each complete self-delimiting block. Stop at an invalid suffix. Put the new block immediately after the sentinel, preserving the previous tail. Handle input zero as the empty tail. A concrete block for a number with $\ell$ binary digits consists of $\ell$ ones, a zero and its $\ell$ digits, with zero represented by one zero digit. Each member has fewer binary digits than its containing code. Parsing, prefix insertion and verification by positions in the bit string are bounded polynomial-bit operations in B. Only the three fixed proofs of the axioms in this interpretation use arithmetic. This alternative also factors through one fixed finite fragment of B.

## The unchanged modal calculus

Use the [absolute and relative deductions](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210/predecessor/MODAL.md) through the first section, before any use of a gate. Here is the precise interface. Absolute reasoning has all classical positive implicational theorems via the ordered leaf. The [finite suppliers](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210/predecessor/logic/Positive.lean) use zero bounds and actual subterm comparisons. For disjunction use $A\lor B=(A\to B)\to B$. The modal leaf gives, from an absolute theorem $[a]P\lor Y$,

$$
P\lor Y,\qquad P\lor[a][p][a]Y,
$$

where $p$ is the **actual number** of $P$. These consequences yield absolute T, Four, monotonicity, distribution and positive symmetry as in the cited proof.

Put $F=[0]1$. A relative theorem $X$ means an absolute theorem $F\lor X$. Write $\neg X=X\to F$, $\langle a\rangle X=\neg[a]\neg X$ and abbreviate conjunction using relative falsity. Relative classical propositional templates lift through the $F\lor$ prefix by positive classical reasoning. A basic label $t$ codes $[n]0\to F$, absolutely equivalent to $F$. Use distinct basic labels for the controls. The following operations all produce relative theorems.

* Basic labels admit relative generalization. More generally for $a$ coding $A$ with absolute $F\to A$, an absolute proof of $A\lor[a]X$ follows whenever $X$ is relative. Use $F\to[0]A$ by Four and monotonicity, then the long modal consequence and T.
* At any $a,b$ one has $\neg B\to([a][b]X\to[b][a]X)$, with $B$ the formula numbered $b$. Lift $X\to([a]B\lor X)$ absolutely through $[a][b]$, use the modal leaf and drop the leading $[a]$ by T. In particular $[a][t]X\to[t][a]X$ holds for basic $t$.
* If $F\to A$ is absolute and $\langle t\rangle\neg A$ is a relative theorem for a basic $t$, then $a$ admits relative generalization. From relative $X$ obtain $[t]X$, hence $A\lor[a][t]X$ absolutely. Under $\neg A$ obtain $[t][a]X$. Lift the implication at $t$ and discharge by the diamond and $\langle t\rangle[t]Y\to Y$.
* On admitted labels use relative S5. The positive symmetry implication gives $Y\to[a]\langle a\rangle Y$ and its dual. A formula $X$ is stable at $a$ when $X\to[a]X$. Then $\langle a\rangle X\to X$, and $\neg X$ is stable too. Stability closes under Boolean operations. An $a$-stable conclusion derived under a guard can be discharged if the guard is possible at $a$. For different admitted labels with one basic, the displayed exchange is reversible by duality and the adjunction of each diamond to its own box.

Only theorems are generalized. Lifting a statement under assumptions means lifting its discharged implication and moving stable hypotheses by distribution.

### Why the propositional proof checks suffice

[The small bootstrap](basis.py) independently solves the detachment equations for the classical [Łukasiewicz proof, Fig. 12](https://arxiv.org/pdf/2304.12827#page=48), using 0 at the dummy discharges. Each leaf of the expanded tree passes the order test because the left bound is either 0 or a subterm of the right bound, possibly the term itself. Consequently every numerical instance works without a substitution rule. In particular the bootstrap gives weakening $A\to(B\to A)$, sharing $(A\to(B\to C))\to((A\to B)\to(A\to C))$, identity and Peirce $((A\to B)\to A)\to A$. The deduction theorem for an implicational deduction from hypotheses follows by identity on the discharged hypothesis, weakening on other leaves and sharing at each detachment.

To derive a tautological inference, curry the premises. Assume all antecedents down the right spine of the result and write $Z$ for its final atom. Also assume $Z\to Y$ for every other atom $Y$, allowing every formula from $Z$. Assign $Z$ false. Split each other atom $Y$ into cases $Y$ and $Y\to Z$. At a complete valuation every true subformula $P$ is derivable and each false one gives $P\to Z$. This follows immediately at an atom. At an implication, a true consequent or a false antecedent gives the implication, and a true antecedent and false consequent give its refutation. Some right-spine hypothesis must be false since the curried formula is tautological, yielding $Z$. To eliminate a split, discharge each branch assumption, obtaining $Y\to Z$ and $(Y\to Z)\to Z$, and detach. Discharge each auxiliary assumption $Z\to Y$ with Peirce. Finally discharge the spine hypotheses and detach the original premises. This proves admissibility of the finite propositional tests with only the ordered leaf, zero and detachment. The truth-table construction and repeated discharge cost at most a fixed-height elementary bound in the local formula size.

## Controls and masked incidence

Under $D,\neg C$ the gate gives $x\to[c]x$ and, at admitted $c$,

$$
\langle c\rangle([d]L\land(y\to r)\land\neg C).
$$

In particular the persistence clause alone needs no relative generalization at the output. For any basic control $t$ put $X_t=M(t,0)$. With row 0, source 0 and output $t$, we have $x=z$ and $r$ absolute. Specialize $[0]L$ by absolute T. Since $x=z$, the first alternative of $L$ gives $y=X_t$. For a distinct basic source $h$ the point instead yields $\neg X_t$, since $[t]H$ implies the relatively refutable $H$. We have both $\langle t\rangle X_t$ and $\langle t\rangle\neg X_t$. No relative lifting at 0 is involved. By the persistence clause, $X_t$ is stable at every distinct basic control.

For every object label and each of the two probe labels $v,u$, choose its own basic control $t_a$ and let the label $a$ be the code of $A=\neg X_{t_a}$. Use distinct controls, including for different object names. Constructor shapes separate the resulting labels from all basic controls. Each has an absolute proof $F\to A$ and both relative possibilities at its control, so each is admitted. At output $a$ use source $t_a$ and row 0. Under $X_{t_a}$ the guard $\neg A$ holds and the persistence clause gives $X_{t_a}\to[a]X_{t_a}$. For any other $s$ the same guard gives $X_s\to[a]X_s$ by changing only the source. This last implication is stable at $t_a$ by basic exchange, so discharge the guard. Thus all controls' bits are stable at all these names.

One additional temporary is used locally. For a fresh basic control $s$ and an old formula $\psi$ let $E=X_s$ and take

$$
K=(\neg E\to\psi)\to F,\qquad k=\operatorname{code}(K).
$$

Choose $s$ above the old names, so $k$ is new by strict growth. No basic control has this shape. Absolutely $F\to K$ and relatively $E\to\neg K$, so $k$ is admitted. As before use output $k$, row 0 and source $s$ to get $E\to[k]E$. For other controls $t$ use source $t$ and discharge the condition $E$ at $s$. Hence all the control bits are stable at $k$ as well. Under $\neg E$ we have $K\leftrightarrow\neg\psi$.

Whenever $X$ is stable at every basic control being used, so is any of its admitted boxes by basic exchange or Four. The implication $[a][b]X\to[b][a]X$ therefore holds for all admitted labels in use. Indeed the guarded exchange above suffices since $\neg B$ is possible at the label's control, including $s$ for $k$. Swapping the pair gives the reverse implication. This reasoning uses the persistence of the entire inference under the control, not a generalization of an undischarged hypothesis.

For test row $q\in\{v,u\}$ let $Q_0=\neg X_{t_q}$ denote its formula, and define

$$
M^*(a,q)=[t_q](Q_0\to M(a,q)),\qquad R(a,q)=\neg M^*(a,q).
$$

Here $a$ may be an object, the other probe or the temporary. Under $Q_0$ the masked and raw atoms agree. One direction is T, and in the other the gate at output $t_q$ gives $M(a,q)\to[t_q]M(a,q)$ under $Q_0$. The masked atom is stable at $t_q$ by Four. At another basic control the guard $Q_0$ persists and the gate gives raw persistence there under that guard. This gives stability of the conditional by cases, then use exchange at $t_q$.

At a different object or probe $b\ne a,q$, work under $Q_0,\neg B$. The gate implies raw persistence into $[b]$. Since $Q_0$ persists at $b$, the masked atom also persists. Discharge $\neg B$ at $t_b$ first, then $Q_0$ at $t_q$. The persistence implication is stable at those controls by basic exchange, and $Q_0$ is stable at $t_b$. For the temporary output $k$ discharging $E$ at $s$ works in place of $\neg B$. Consequently Boolean combinations and boxes of the masked atoms are stable at absent names, with rebinding allowed. At a different box use the exchange on control-stable formulas just proved. At the same box use Four. Treat $F$ as the relatively false constant. Numerical labels of atoms are opaque in this induction.

## Empty, copy and pointed adjunction

**Empty.** Fix output $o$ distinct from the probe $q$, either an object or the other probe. Use source $h=d=q$ under the guards $Q_0,\neg O_0$, where $O_0$ is the formula numbered $o$. They persist through $o,q$. Under the row box, $z=x$ holds, $r=[o]Q_0$ holds by persistence, so the first alternative of $L$ gives $y$ throughout the row box. Mask and discharge the controls to obtain

$$
\langle o\rangle[q]\neg R(o,q).
$$

For all discharges below, the concluding formula is control-stable. A guard involving another control persists by the preceding lemmas.

**Pointed adjunction.** Fix object source $a$, row $q$, output $o$ distinct from both, and an old masked formula $\psi$ without free $o$. The output may again be the other probe. Choose the temporary $k$ just constructed for $\psi$.

1. Under $E,Q_0,A$ where $A$ is the source formula, apply the gate at $k$ with source $a$ and row $q$. All guards persist through $k,q$, and $K$ is false there. In the row box $r=[k]A$ is true, since $A$ is a control bit up to negation. Thus $y\to x$ and $x\to y$. Mask and discharge the three guards at their distinct controls. The result is an **exact copy**
$$
\langle k\rangle[q](R(a,q)\leftrightarrow R(k,q)).
$$

2. Under $\neg E,Q_0,\neg O_0$, use output $o$ with source $k$ and row $q$. The guards persist through $o,q$. The formula $K$ agrees with $\neg\psi$ there. So does $r=[o]K$, by stability of $\psi$ at $o$ and by lifting the discharged implications under the stable $\neg E$. The point clause yields $\psi\to R(o,q)$. Under $[q]$, $y\to x$ retains every old member. If $R(o,q)$ and $\neg R(k,q)$ then $x\to(r\to y)$ forces $\neg r$, hence $\psi$. Thus after masking and discharging the three controls the result is
$$
\langle o\rangle\big((\psi\to R(o,q))\land
[q]\big((R(k,q)\to R(o,q))\land
(R(o,q)\to(R(k,q)\lor\psi))\big)\big).
$$
Discharge $\neg E$ **before** using the exact copy. No two opposite settings of the same control are required simultaneously.

3. At the $k$ witness of step 1 take the $o$ witness of step 2. The boxed equality is stable at $o$ by absence. Compose inside the row box. The result of replacing $k$ by $a$ in the display has no free $k$, so the first witness discharges.

With $\psi=F$ the last display gives exact copying at any requested distinct output. This covers ordinary renaming and copying at a probe.

## Interpreting ordinary AS

Use object names for ordinary variables. Define

$$
\begin{aligned}
\mathcal E(x,y)&=[v](R(x,v)\leftrightarrow R(y,v)),\\
S(v,x)&=\langle u\rangle R(v,u)\land[u](R(v,u)\to\mathcal E(u,x)),\\
D(x,y)&=\langle v\rangle(S(v,x)\land R(y,v)).
\end{aligned}
$$

Here $u$ is allowed in the first argument of $\mathcal E$ and the inner $v$ is rebound. Translate identity by $\mathcal E$, membership by $D$, falsum by $F$, implication homomorphically and quantification by the corresponding box.

The boxed comparison $\mathcal E$ is an equivalence and is stable at $v$ by Four. If $S(v,x),S(v,y)$ then a $u$ witness for $R(v,u)$ gives $\mathcal E(u,x),\mathcal E(u,y)$, hence $\mathcal E(x,y)$. Discharge the witness by absence. Equality preserves $S$ by the same transitivity under $u$. It therefore preserves $D$ in its first argument, and the boxed comparison preserves its second argument. Repeated arguments use the two steps consecutively.

To obtain $\langle v\rangle S(v,x)$, take a $u$ copy of $x$ with test $v$. Take a fresh object $a$ empty with test $u$. Carry $\mathcal E(u,x)$ along by absence. Apply pointed adjunction at $v$ with source $a$, test $u$ and $\psi=\mathcal E(u,x)$. This formula is stable at $v$ by Four. The current point gives $R(v,u)$ and hence $\langle u\rangle R(v,u)$. The upper clause and the empty source give the universal clause of $S$. Discharge the empty and copy witnesses, since the goal has neither $a$ nor $u$ free.

A fresh empty output at $v$ has no $D$ members. For adjunction take old object $a$ and element $p$. At a $v$ representative of $p$ apply pointed adjunction to $a$ at a fresh object $o$ with row $v$ and $\psi=S(v,p)$. The distinguished point gives $D(p,o)$. For a fresh test object $t$, the lower comparison gives $D(t,a)\to D(t,o)$. Conversely, at the $v$ witness of $D(t,o)$ use the upper comparison. It gives $R(a,v)$, which with $S(v,t)$ yields $D(t,a)$, or $S(v,p)$, which gives $\mathcal E(t,p)$ by uniqueness at that representative. The boxed comparisons remain available by Four. Carry the hypotheses under $t$ by absence and discharge the $v$ witness by independence of the resulting existential statement. Thus we have the ordinary empty and adjunction axioms with membership and equality congruence, without using Extensionality.

To compile first-order inferences use the [two-pool proof comparison](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210/predecessor/MODAL.md). Compare translations with disjoint binder pools and the equalities of the corresponding free arguments. At a binder compare the bodies with the additional equality of the two binder names. To pass a universal to the second body take a copy of the second name at the first. Carry the outside equalities by stability. Apply the first universal there and use the body comparison. Discharge the copy and generalize on the second name carrying the assumptions by absence. Reverse symmetrically. For intersecting pools choose fresh disjoint copies, making each comparison by one strict descent. This covers capture-avoiding substitution at a variable as well as renaming and repeated arguments. Detachment and cuts use the supplied derivations. Relative falsum yields an absolute proof of $F\lor F$, hence $F$ and finally numeral 1 by T.

## Uniformity, cuts and numerical labels

Use [Damnjanović §13, p. 50](https://arxiv.org/pdf/1707.03531#page=50) for the direction $Q\le_I\mathrm{AS}$ without Extensionality. Fix its interpretation and the finite AS proofs of totality, domain, congruence and all translated Q axioms. These are constants. Translate any supplied ordinary Q proof with cuts by relationalizing terms and using the fixed logical translations. This step need not find a new interpretation or eliminate cuts. The proof-code convention and guard on the use of fixed external proofs are as in the [pointed-adjunction argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/bb191-independence-20261128/pa/191-Q-native.md).

Here are explicit bounds on the form of the compiler. First allocate all names as indices on flat syntax. Using the largest already constructed **numerical formula code** as the next fresh index is unnecessary. Let $m$ bound the flat input size at a given pass. References may be unfolded into a tree of size at most $(m+2)^{m+1}$. A fixed-template traversal branching to a bounded number of strict children and making scans of the current context has size at most $(m+C)^{C(m+1)}$ after increasing a fixed $C$. Use a fixed number of such passes for relational translation, binder pools, the direct and fresh-copy comparisons, absence and insertion of the positive propositional and modal suppliers. At a binder, a new argument is a copy at two supplied names. The copy and representative proofs use a fixed finite list of local formulas, with no call back to the comparison on the entire enclosing proof. A temporary's $\psi$ in the AS compiler is just $F$, $\mathcal E(u,x)$ or $S(v,p)$. The source axioms have fixed finite proofs. Hence this does not recursively insert successively larger proof trees as new formulas to be normalized.

Use small increasing indices $n$ in the code of each basic control, then its negated bit to form each movable name. The temporary can use a fresh control above the ordinary **indices**. To see separation of shapes, a movable has the form $M(t,0)\to F$ and a temporary has the form $(\neg E\to\psi)\to F$. The latter is neither a movable nor a basic control. Alternatively one may make a single additional jump above the largest old label before forming the temporary, reusing that control for disjoint local invocations. Suppose $L$ bounds the resulting flat work, including context-discharge templates and name indices. Each constructor is polynomial in its larger child. A path of at most $L$ such operations gives codes at most $(L+C)^{C^L}$ after adjusting $C$. This estimate covers the modal use of an *actual formula number* as a label. Local inequalities in the ordered proof recipes are checked at the actual operands. Pack the proofs as arrays of explicit binary blocks using the size bound. All computations, syntactic tests and proof references have fixed-height elementary bounds. Bounded induction in EFA on these arrays verifies the emitted deductions. This supplies a translation on arbitrary internal proof codes rather than a conversion just for each externally fixed Q derivation.

## Variant checks

Here is a complete propositional interface. Write $t=M(h,h)$. In the forward direction assume $z,t$, $r\to H$, retention $y\to x$ and the upper bound $x\to(r\to y)$. Require that $L$ follows regardless of $C$. With the added conditions $\neg C$ and $y\to r$ require the point clause. In the reverse direction assume $\neg C,r\to H$. Require that the point clause implies $y\to H$, and that $L$ implies retention and the upper bound. Whenever also $x=z=t$ and $r$ is true, require that $L$ implies $y$. The last condition is precisely the two diagonal calls, $h=d$. These truth-table tests suffice because $r\to H$ follows by T, the $C$ guard is maintained in the reversed uses, and only the two diagonal calls use more than retention and the upper bound. All clauses here are object-level propositional calculations. Equality of slot values in the diagonal call is literal identification of the corresponding atoms.

Another matrix is

$$
L=((y\to x)\to(((z\to x)\to((x\to r)\to y))\to C))\to C.
$$

Under $\neg C$ this gives retention and $(z\to x)\to((x\to r)\to y)$. When $x$ is true the latter says $r\to y$. When $x=z$ and $r$ is true it gives $y$ regardless of $x$. With $z$ true the condition reduces to the required upper bound. This handles the 149-state word.

* The original, longer matrix was $L=((y\to x)\to((x\to(r\to y))\to(z\to C)))\to C$. Under $\neg C$ it expresses $z\land(y\to x)\land(x\to(r\to y))$. In that matrix the diagonal can be combined with retention by replacing $(y\to x)$ and $z$ by $((z\to y)\to x)$. In the ordinary interpretation $z$ is true and the implication reduces to $y\to x$. Syntactically it entails $y\to x$. In the two uses requiring the diagonal, $h=d$ gives $x=z$, and $(z\to y)\to z$ implies $z$ by Peirce. Thus the same proof works.
* The point $y\to r$ can be weakened to $y\to H$. In the ordinary interpretation $r$ implies $H$ at the witness. In the reverse proof $H$ itself forces the needed test by the fixed control assumptions. This change does **not** license replacing $r$ by $H$ in the upper bound of the matrix. Indeed take $d=0,c=1$, $H=(M(1,0)\to F)$ and a source variable $v_h$ assigned the empty set. At the saved point $x$ is true and $H$ is equivalent to $\neg y$. Either version of the point clause forces $\neg y$. The proposed upper clause $x\to(H\to y)$ now fails at that point. This obstruction is to the proposed literal interpretation.
