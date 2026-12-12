# Excluding binary numeral bounds in B by short finite consistency proofs

This strengthens the [literal successor-numeral conclusion at 147](README.md) and [at 187](B187.md). The full histories, proof codes and cuts are unchanged. A binary numeral denotes an ordinary written term, for example starting at zero and replacing the previous term $s$ by $2\cdot s+b$ for the next bit $b$, with one occurrence of $s$. Its value may be exponential in the length of the purported proof.

**Claim.** With $B=I\Delta_0+\Omega_1$ and either $k=147$ or $k=187$, $B+\mathrm{Con}(B)$ proves the nonexistence of a B proof of $\mathrm{BB}(k)\le \bar n$ with a binary numeral $\bar n$. The same holds for exact values. The quantification is internal over proof codes and numeral strings. There is no need to assume the existence of a complete $n$-step rectangle for every value of $n$ in B.

We use the [ordinary B convention](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/machines/b-bb100000-20261127/B-ORDINARY-PRESENTATIONS.md) with shared earlier lines, unrestricted cuts, and the [explicit Q proof grammar](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/q218-baseline-20261127/ORDINARY-CONSISTENCY-COMPARISON-AUDIT.md#q-axiom-and-rule-check-against-the-actual-file). Write $|x|$ for binary length and $\Box$ for B-provability. Let $H$ denote the existence of a halting history for the fixed table. The previous argument gives $B+\mathrm{Con}(B)\vdash\neg\Box\neg H$.

## The short extraction bound holds on supplied rectangles in B

For each of the two machines there is a fixed increasing polynomial $P$ for which B proves
$$
 \mathrm{Rectangle}(h,t)\ \to\
 \exists q\big(\mathrm{QRef}(q)\land |q|\le P(|t|+1)\big),
$$
where the rectangle has duration $t$. Only the final proof has this small size. A fixed polynomial in the bit length $s=|h|+1$ pays for the entire extraction and its verification, since $t\le s+O(1)$.

For 147 use the [last-epoch estimate](no-B-converse.md#the-relevant-proof-is-small). The list of reached commands and their fields has polynomial bit size in $s$. The test for the last renewal and the partition into consecutive slow runs are bounded scans. Both binary-length descents, for the cursor between slow runs and for the AX remainder inside a run, are bounded inductions on that list. Each needed formula field has numerical size polynomial in $t+1$. The proof of the node bound $16(b+1)^2$ for a $b$-bit code can use bounded induction over the nodes of the already available expanded trees, whose coarse numerical size bound is in the [resource calculation](three-leaf-resources.md).

For 187 use the [candidate prefix sums](../arithmetic/Separation-187.md#a-prefix-sum-proof). The number of completed candidates is at most $t+1$. The recurrence and signed prefix tables through seed $N\le t+2$ use polynomially many bits in $s$. The divisions into diagonals and their initial blocks are scans of indices at most $N$. The prefix inequalities use bounded induction with those arrays as parameters and ordinary polynomial comparisons, replacing a square-root comparison by squaring when needed. The stack projections are bounded by reached values. The result bounds the seed by $64+|t+2|$ and the command count by a polynomial in $|t|+1$.

For both machines the arithmetic trace checks, polynomial-size proof templates, compact renaming and the [fixed interpretation in Q](finite-U.md) are verified on supplied or polynomial-bit arrays in B. The sharper output size estimates are integer inequalities on these arrays. No total exponential or unwitnessed descent along a large search is required.

## A proof generator for finite Q consistency

For $m$ bounded by a fixed polynomial in the length of an available input $p$, B can produce and verify an ordinary B proof of the sentence
$$
 C_m\equiv\forall q\,(|q|\le \underline m\to\neg\mathrm{QRef}(q)),
$$
where $\underline m$ may use $m$ successor symbols. The generated proof has bit size polynomial in $m+1$. Compare the finite consistency upper bounds in [Pudlák, Theorem 3.1(2)](https://users.math.cas.cz/~pudlak/inco.pdf#page=11). We give the relevant printer explicitly at paper level, since an external length bound alone would not justify B's verification of the printer. This construction proves finite consistency of **Q** in B and does not require B to be finitely axiomatized.

**Fixed syntax and term lemmas.** Use codes of explicit syntax trees. A finite assignment $a$ is a list of variable-index and value pairs with the most recent entry taking priority, default zero. Invalid lists may be interpreted as empty. Updating variable $i$ to $u$ prepends one pair to the valid list or to the empty default. Lookups satisfy the ordinary same-index and different-index equations. Size is polynomial in the input lengths. B proves these facts by bounded scans. It proves total term evaluation on a supplied Q term and assignment. Indeed for each node of a written term, the value length is at most the number of symbols below and including it times $|a|+2$. For successor one extra bit suffices. Addition and multiplication cost at most the sum of the two lengths plus one. A bottom-up array of all values and the arithmetic checks has a fixed polynomial bit bound. Bounded induction proves the term equations, agreement under identical values at the occurring variables, and the ordinary term substitution identity on supplied trees. All these are fixed proofs in B. The syntax facts used below, including capture checks, depths and matching children in a literal substitution, are proved the same way.

**Signed stages.** For each $j\le m$ print a formula $S_j(F,\sigma,a)$ saying that the formula code $F$ has the indicated truth sign at $a$ through depth $j$. The depth here counts logical connectives, with atoms at depth zero. The two signs are $+$ and $-$. Stage zero checks False and equality by their signed atomic truth conditions. At stage $j+1$ use the same atom clause and a disjunct for compound formulas of the form
$$
 \exists u\ \forall v\ \exists F',\sigma',a'\,
  \big(\mathrm{Next}(F,\sigma,a,u,v,F',\sigma',a')
   \land S_j(F',\sigma',a')\big).
$$
The compound test itself is fixed. The fixed graph $\mathrm{Next}$ selects its child, sign and updated assignment by these rules.

| Formula and sign | Selection |
|---|---|
| $A\to D,+$ | For $u=0$ choose $A,-$. Otherwise choose $D,+$. |
| $A\to D,-$ | For $v=0$ choose $A,+$. Otherwise choose $D,-$. |
| $\forall i\,A,+$ | Choose $A,+$ with $i$ set to $v$. |
| $\forall i\,A,-$ | Choose $A,-$ with $i$ set to $u$. |

An implication leaves the assignment unchanged. The graph is total and single-valued for a legal compound, by the fixed syntax and assignment lemmas. Thus the positive implication is a disjunction, the negative one a conjunction. The two universal cases are respectively universal positive and existential negative child satisfaction. Each of the four displayed reductions is proved by a fixed logical argument with a placeholder predicate for $S_j$. The unused universal input may be instantiated at zero and the unused existential chosen zero. Equality replacement at $S_j$ follows by a structural traversal with shared subformula equivalences if it is not a primitive rule.

There is just **one** occurrence of the preceding stage in the printed definition, with variable arguments. Freshen bound variables by small indices. Expand the Boolean abbreviations using implication and False with one occurrence of each argument. The fully printed formula at each stage has polynomial size in $m+1$.

**Unrolled logical proofs.** Print the following results for successive depths, always retaining the previous results as already proved lines.

1. $S_{j+1}$ agrees with $S_j$ on formulas of depth at most $j$, for either sign. The signs of $S_j$ are complementary on that range. The initial claims are the atom equations. The successor claims use the immediate child equations and the preceding agreement or complementarity. This gives compositional laws for the single positive predicate $S_m$ on formulas of depth at most $m$, using agreement on children.
2. For formulas of depth at most $j$, $S_m$ agrees on assignments that agree at the free variables. Also, for a legal free-for substitution, $S_m(A[t/i],+,a)$ is equivalent to $S_m(A,+,a[i\mapsto\mathrm{val}(t,a)])$. Use the term lemmas at atoms and the child results under implication. For a binder at $i$ the outer assignment update is superseded by the binder's own update. For a different binder at $b$, if $i$ occurs free below it then the capture test excludes $b$ from $t$. Evaluation of $t$ is therefore unchanged by the update at $b$ and the two updates commute on lookups. Otherwise use agreement at the free variables. Literal substitution does not change connective depth.
3. In a purported Q proof of length at most $m$ bits, all formulas have depth at most $m$ and there are at most $m$ rows. For $j=0,\ldots,m$ prove that every row among the first $j$ that is present is positive under every assignment. Keep the proof code universally quantified under the proof-check hypothesis. The successor step splits on the fixed finitely many row tags. Each of the seven Q and six equality axioms is verified by a fixed number of compositional reductions and its ordinary B proof. If needed choose $m$ at least their fixed maximum depth. The propositional axiom instances follow by the implication and False laws. Universal instantiation uses the substitution result. Distribution uses the universal law and implication. Vacuous quantification uses agreement. MP uses two prior rows, and generalization uses the earlier row at the updated assignment. The last row of a refutation is False, contradicting the atomic equation.

All universal statements at these stages are **written theorems**. No induction on a formula containing $S_j$ or $S_m$ is used in the printed proof. Each succeeding assertion is derived from its predecessor by a fixed number of logical templates and arithmetic syntax lemmas, with structural equality replacements as described above. Implications to hypotheses may be discharged locally, with earlier universal theorems retained by reference. Numeral successor comparisons cost polynomially many symbols in $m+1$. Every displayed placeholder is replaced by a literal formula, with the previous proof referenced by line number. No proof tree is repeatedly copied.

**Verification inside B.** Store the lists of stage strings, their fresh-variable ranges and the start and end rows of each template block. For a fixed template, substitution of the appropriate displayed formulas and variable names preserves each logical rule. The necessary side conditions are freshness, matching earlier subformulas and references, and the fixed syntax tests. Structural equality replacements can be printed child first with one pair of implications per visited subformula and fixed implication and quantifier congruences. Earlier line references prevent expansion of the child proofs. A bounded array invariant checks that each completed block is a valid proof prefix and its last rows are the listed stage assertions with the indicated indices. The successor check uses the fixed local template verifications, not the truth of any stage assertion. All loops and all strings including verification histories have polynomial size in $m+1$. Since $m$ is polynomially bounded by $|p|+1$, a fixed number of smash operations on the available $p$ funds these arrays. Bounded induction on their indices verifies the output. One can use fixed arithmetic definitions as graph formulas throughout, so expansion to the raw B language does not introduce a succession of nested new function definitions.

## Proof of the claim

In B take a putative proof $p$ of a binary numeral upper bound. Its final term has at most $|p|$ symbols up to a fixed linear framing constant. Print a B proof that the term has bit length at most $d=C(|p|+1)$ using one application of the length bound for $2x+b$ at each successive written bit. Use a fixed $C$ covering the coding convention. This proof is polynomial in $|p|+1$ even if every line repeats the term prefix.

Let $m$ be at least $P(d+1)$ and the fixed axiom depth threshold. The preceding generator supplies a B proof of $C_m$. The calculation of this one fixed polynomial on the small parameters can be proved with polynomially many symbols in $|p|+1$ by ordinary numeral computations. If a complete rectangle of duration $t\le\bar n$ existed, the short extraction theorem would give a Q refutation of length at most $P(d+1)$. The printed proofs thus give a B proof excluding all such rectangles. The assumed bound specializes to this table, so append it and derive $\neg H$. The whole transformation on supplied proofs is verified in B. Therefore a proof of the claimed upper bound yields $\Box\neg H$, excluded by $B+\mathrm{Con}(B)$. An exact value gives the same upper bound.

This argument establishes a proof transformation. It does not assert that B proves $C_m$ uniformly for all numerical $m$, that an arbitrary binary number pays for its full computation rectangle, or that a term built using arbitrary iterated smash has the required polynomial bit bound. The finite proof generator is given as a paper construction. Its complete numerical output has not been emitted or checked by a proof assistant.
