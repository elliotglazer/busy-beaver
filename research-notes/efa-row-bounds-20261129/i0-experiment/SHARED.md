# Smaller I0 tables using shared definitions and level histories

| Source theory | First compiled | Compressed interpreter | Shared definition rules and level histories | Also use trees as variable names |
|---|---:|---:|---:|---:|
| Direct proper-ultrapower axiom in ZFC | 20,490 | 9,089 | 6,547 | **6,123** |
| Rank-plus-two self-embedding and dependent choice in ZF | 13,720 | 4,926 | 4,105 | **3,858** |

Each number counts all the working states of a generated binary table on blank tape. For the last column the direct table has 1,171 interpreter states and 4,952 loader states. The rank table has 1,165 and 2,693 respectively. Both still exceed 451 before counting any loader states.

## Changes to the logical search

The ordinary source sentences are the same up to definitions. Previously the ROM included the universal closure of a biconditional for every dictionary entry. Both sides of each biconditional were copied into the program twice. A new Horn judgment now stores a ground pair of the left and right formulas with their displayed parameter variables free. Two fixed rules infer either direction as an open theorem. Applying generalization and propositional logic recovers the original closed biconditional. In the other direction instantiate the old closed theorem at its own free variables (renaming first) and apply propositional logic. The predicate dictionary is acyclic, so eliminating open definitions uses the same fixed bound on nesting as before. The judgment for definition records is private to the proof checker; the two consuming rules and the fixed entries exhaust its uses.

The new rank predicate asserts that some history \(h\) contains \(V\) and that every \(a\in h\) satisfies
\[
 x\in a\ \longleftrightarrow\ \exists b\in h\cap a\ (x\subseteq b).
\]
It also asserts \(\lambda=V\cap\mathrm{Ord}\). In ZF, induction on membership in \(h\) shows that every \(a\in h\) is a cumulative level. Indeed, if \(b=V_{\alpha_b}\) for each \(b\in h\cap a\), then \(a=\bigcup_{b\in h\cap a}\mathcal P(V_{\alpha_b})=V_{\sup_{b\in h\cap a}(\alpha_b+1)}\). The empty supremum gives \(V_0\). Conversely take \(h=\{V_\beta:\beta\leq\lambda\}\). Since \(V_\lambda\cap\mathrm{Ord}=\lambda\), the formula picks out the correct indexed level, including successor levels needed for the direct axiom. This is a fixed proof in the ordinary theory. [Button's history definition](https://discovery.ucl.ac.uk/id/eprint/10126813/11/Button_level-theory-part-1-axiomatizing-the-bare-idea-of-a-cumulative-hierarchy-of-sets.pdf)

The last column permits **all finite binary trees** as variable names. A leaf differs from a pair, and two pairs differ exactly when their left children or their right children differ. The four rules for these cases replace the unary disequality rules. A variable name no longer needs a formation premise. Lists of names use genuine raw pairs with a leaf terminator. Lookup and capture-free substitution still compare the whole name for equality, independently of how the same bits might parse in another sort. The old fixed closed ZF axioms use distinct names consisting of nested pairs. New source formulas assign distinct labels to variables in scope by enumerating trees by size. Any finished ordinary derivation uses finitely many labels. Reading its labels as their binary strings with a leading delimiter gives distinct ordinary natural numbers with an elementary bound in the supplied strings; renaming in the opposite direction can use nested pairs or a compact injective tree code. These translations preserve every occurrence, binding, freshness test and free-variable side condition. The fixed Horn judgments and formula constructors retain disjoint tags within each of their two sorts. A separate decoder checked the ROM for both modes.

## Reproduction

From this directory run the following commands. Node 24 was used. Omitting the final option produces the two intermediate tables.

~~~powershell
node build.mjs direct --compact --shared-defs --tree-names
node build.mjs rank --compact --shared-defs --tree-names
~~~

| File | SHA-256 | Blank loader steps | Stack instructions checked during decompression |
|---|---|---:|---:|
| [6,123-state direct table](direct-tree-compact.tm) | 45a80ec637c5677e5410831005e121e5b8a004152e1e255698cd436e0c7cb178 | 15,621,429 | 64,547,590 |
| [3,858-state rank table](rank-tree-compact.tm) | 32e65407dde2de4dd973a41f263e27e1c5ef60c858568916656c57d4ea1809fd | 4,623,987 | 30,902,021 |

The finite checks cover header returns, the local tape operations, the transition quotient, the unpacked proof-rule image and start-up. The [direct](direct-tree-compact.json) and [rank](rank-tree-compact.json) receipts give their counts. The ordinary consistency calibration depends on the mathematical arguments in the [direct construction](README.md) and the [rank consistency transfer](../I0-rank-transfer.md), together with the inherited simulation. The new counts do not establish the EFA numerical theorem on their own.
