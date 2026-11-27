# Every ordinary Q proof has shallow UI annotations

27 November 2026. Let n be the bit length of an ordinary G proof p for Q. There is a B-provably polynomial transformation that preserves the final formula up to a uniform injective renaming fixing 0,1,2,3. It keeps every original line conclusion as a corresponding line of the new proof under that same renaming. For an ordinary refutation the last formula remains literally False. All cuts, arbitrary quantifiers and shared references are permitted. In the new proof every UI annotation is one of the following terms:

    0, v_i, S(v_i), v_i + v_j, v_i * v_j.

The variable indexes are less than 2n+O(1). Their full collection is generated on unary n by two finite loops, with O((n+1)^2) terms. The statement is unconditional for supplied ordinary proofs; the presence of arbitrary UI terms in a supplied proof no longer requires an arbitrary independent annotation dictionary. There is no claim here that all quantified formula roots of the transformed proof are generated on unary n.

## Protected renaming

Collect all labels in the original formulas and UI annotations together with 0,1,2,3. Assign numerical ranks in increasing order. All original fixed EQ/Q axioms remain literally unchanged and injectivity preserves capture, free occurrence checks and every GEN index. Start the fresh counter just past the last rank. Every placeholder gets a new label, disjoint from every label in the complete original proof and from all other placeholders. Sites with the same original x are intentionally replaced by the same placeholder for the same term-tree node.

## One complete UI theorem

Consider a validated, already compacted instance U -> A[t/x] with U=forall x A. If t is shallow, keep the original line. If x is absent, use the same theorem with annotation zero. Otherwise start with variable UI to produce U -> A[h/x], using a fresh h. Regard h as the pending root of the explicit syntax tree for t.

At a stage with U -> B, let v be the fresh variable for a currently pending term node. For an original leaf use s=0 or its original variable. For an internal node use S(v1), v1+v2 or v1*v2, with new variables for the children. The new theorem is U -> B[s/v]. GEN is used only on already proved theorems. Here are its actual original G rows, numbering the prior theorem as row 0. Write Uv=forall v U and Bv=forall v B.

| Row | Ordinary formula | Original rule |
|---|---|---|
| 1 | forall v (U -> B) | GEN 0 |
| 2 | (forall v (U -> B)) -> (Uv -> Bv) | QK |
| 3 | Uv -> Bv | MP 2,1 |
| 4 | U -> Uv | V |
| 5 | (Uv -> Bv) -> (U -> (Uv -> Bv)) | K |
| 6 | U -> (Uv -> Bv) | MP 5,3 |
| 7 | (U -> (Uv -> Bv)) -> ((U -> Uv) -> (U -> Bv)) | S |
| 8 | (U -> Uv) -> (U -> Bv) | MP 7,6 |
| 9 | U -> Bv | MP 8,4 |
| 10 | Bv -> B[s/v] | UI with s |
| 11 | (Bv -> B[s/v]) -> (U -> (Bv -> B[s/v])) | K |
| 12 | U -> (Bv -> B[s/v]) | MP 11,10 |
| 13 | (U -> (Bv -> B[s/v])) -> ((U -> Bv) -> (U -> B[s/v])) | S |
| 14 | (U -> Bv) -> (U -> B[s/v]) | MP 13,12 |
| 15 | U -> B[s/v] | MP 14,9 |

The V premise is valid since v is fresh for the complete U. Every pending variable occurrence in B lies in a partial copy of t at an originally free occurrence of x in A. When s contains fresh child variables, no binder of A can capture them. At an original variable leaf y, the given free-for condition on t forbids a binder y above each such active x location. The intervening partial term contains only function and variable constructors. Therefore the shallow replacement is literal and capture-free even if binders y occur elsewhere in A. Binders x which blocked original substitution never contain an active placeholder. After all nodes are processed the final conclusion is exactly the compacted original UI formula.

For each old MP and GEN use the actual last row index of its earlier translated block. Keep all other original non-UI rules. No antecedent axiom is introduced in place of a proved earlier line.

## Size and B verification

An expanded nonvacuous term of s nodes uses one initial variable UI and 15s later rows. These replace one original row. The total number of output rows is at most the old row count plus 15 times the sum of explicit UI annotation node counts, hence O(n). The nonvacuous expanded nodes use one fresh variable apiece. An unused root allocated while detecting a vacuous annotation also costs at most the size of that annotation. Thus at most n+O(1) original ranks and n+O(1) fresh labels are needed.

A partially expanded term has at most the original s nodes: the frontier consists of one variable standing for each pending subtree. If A uses x repeatedly, each partial term is copied at every originally free occurrence. Each resulting B therefore has O((|A|+1)(s+1)) tree nodes. Intermediate Hilbert formulas make a fixed number of copies of U, B, B[s/v] and their single-binder versions. With O(log(n+2))-bit output labels, every printed formula has O((n+2)^2 log(n+2)) bits, and O((n+2)^4) is a conservative bound for the entire ordinary packet with all markers and shared references. All transformations, free-for checks, references and finite inductions over pending nodes operate on polynomial-size explicit arrays. Fixed smash bounds in B suffice.

For use in a blank phase, the stock on index bound M has 1+2M+2M^2 terms. Given a genuine principal universal formula forall x A, a phase can generate every shallow UI target A[s/x] by the guarded DAG substitution already implemented in minor_completion.py. The other logical quantifier data are similarly determined: the first universal of QK specifies both its bodies, the universal in V specifies its body and binder, and a GEN conclusion specifies its premise. The transformed principal universal formulas may include U, B and partially expanded t inside newly introduced shells. Their unary acquisition, the required Boolean phase resource bound, and the literal state allocation remain separate open obligations.

## Checked packets

shallow_ui_normal.py implements the complete transformation and checks its output with ordinary_q_checker.py. shallow_ui_normal_checks.py passed 30 UI/MP/GEN derivations, a 20-row shared proof transformed into 80 checked rows, a vacuous case, and all thirteen fixed heads. A test with 1,050 nested quantifiers produced 46 checked rows and four shallow annotations. Negative controls rejected a capturing leaf, a V binder colliding with its premise, and a mismatched GEN binder.

SHALLOW-UI-EXAMPLE.json contains a literal ordinary G packet for (forall x x=x) -> S(S(0))=S(S(0)). It has 46 rows and 5,726 bits; the SHA-256 of the big-endian encoded natural is 9b7ec93c2647a3bdc7252ae29ceb06035e2875983edd4f43e3e86ac574441ad2. This is a theorem prefix, not a Q contradiction.
