# Independent review of the finite-depth obstruction

19 November2026. Root reviewed q/astra62/FINITE-DEPTH.md against the exact ordinary checker and the two cited primary sources. This accepts a conventional mathematical argument, not a Lean certificate. It supersedes the previous status that the proposed NW lemma was merely open in this campaign.

## Statement and fixed conventions

Let T be the conventional finite-signature S2 presentation of B=I-Delta0+Omega1, with ordinary first-order proofs, explicit formula trees, binary numerals, and shared references to earlier proof lines. Assume T is consistent. The Q predicate is the archived ordinary Hilbert/G predicate, including unrestricted cuts through MP and quantified formulas.

T cannot prove the following replacement assertion for fixed standard C,D:

    Every ordinary T refutation u yields an ordinary Q refutation z
    with at most (|u|+2)^D rows and logical depth at most
    C*(binary_length(|u|+2)+1).

The same conclusion holds with any fixed polynomial of that outer binary length as the depth bound. The campaign's NW assertion implies this replacement assertion, using the ordinary internal Q/T consistency comparison and term bounding. Consequently T cannot prove NW. This is a conditional unprovability conclusion under consistency of T, not a claim that the replacement assertion has a standard counterexample refutation.

## Source interfaces independently checked

Buss, *First-Order Proof Theory of Arithmetic*, section4.3.1, explicitly gives the internal implication Con(Q)->Con(S2), already in S1_2 and in B. Its contrapositive supplies the needed refutation-existence comparison. Standard feasible recoding transfers the ordinary Q proof predicate to the archived G format. The comparison is ordinary consistency, not Herbrand consistency or bounded-rank consistency.

Pudlak, *Incompleteness in the finite domain*, sections2.1,2.4 and Theorem3.1(1), supplies an n^epsilon lower bound for T proofs of finite Con_T(n), for consistent polynomial-time axiomatized extensions of S1_2 in the stated presentation. His proof convention permits reuse of earlier lines while formulas are printed in full. The parameter n bounds proof-string length; its numeral has logarithmic length. No stronger conjectural lower bound is used.

Sources: https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf and https://users.math.cas.cz/~pudlak/inco.pdf .

## The new short finite-soundness argument

The key derived lemma gives T proofs of length polynomial in d+log(m+2) excluding Q refutations with at most m rows and logical depth at most d, for each fixed standard d,m. The formula permits arbitrary term sizes and variable labels. It does not uniformly quantify over d and assert the existence of all these proofs in T.

Its partial truth construction passes the size audit. A signed game state contains a formula and sparse assignment. An implication with positive sign lets the existential player select the negative antecedent or positive consequent. With negative sign the universal player selects the positive antecedent or negative consequent. A positive universal uses the universal player's value for its binder; a negative universal uses the existential player's value. Terminal states persist. A single, fixed arithmetic transition graph describes these moves.

Starting with the signed terminal test, the j+1-th game formula contains just one occurrence of the j-th formula, under exists/forall/exists move quantifiers. Therefore expanding every helper graph still gives polynomial tree size in j. This is not a DAG abbreviation hiding exponentially many formula copies. Signed complementarity and stability at surplus game rounds have ordinary proofs assembled in j external stages. Each stage uses the preceding universally quantified theorem by line reference. Stability gives compositional clauses with one fixed depth-d truth formula on both parent and children.

Term evaluation is feasible here because terms are explicit trees. With k nodes and assigned values of at most L bits, their values have O(k*(L+1)) bits. Storing all node values has polynomial total size. This would require a different argument for compressed expression DAGs. Sparse assignments permit arbitrary new quantified values; they are not bounded by the proof code. Lookup, update, evaluation and substitution have fixed bounded graph proofs in T. Formula agreement and capture-free substitution then use d external stages and the fixed partial truth formula, so their proof sizes stay polynomial in d.

Local axiom and inference soundness follows for the same partial truth formula. The fixed Q axioms hold in T's entire arithmetic universe. In MP both premises are evaluated at the same assignment. In GEN the premise is valid at every updated assignment. The ordinary shadowing and free-for requirements are retained for UI.

For a supplied legal proof z of length l<=m, let Phi(i) mean that every row before min(i,l) is valid. Local soundness proves Phi(i)->Phi(i+1), including the constant case i>=l. Phi may be unbounded. The argument does not apply a bounded-induction axiom to it. Instead derive the universally quantified doubling statements

    forall a (Phi(a)->Phi(a+2^j))

for j=0,...,ceil(log2(m+1)). Two instances of the preceding statement derive the next. Each binary numeral2^j has O(j) symbols, and the earlier proof line is shared. The total proof length is polynomial in d+log(m+2). Applying the final statement at0 contradicts the final False row. This pays for the exact point where a direct unbounded-induction argument inside B would have failed.

## Application and limits

Term bounding turns the ordinary internal T-to-Q refutation comparison into a polynomial bound on the bit length of a Q witness. Apply the hypothesized NW theorem and term bounding again, or its duplicate-free width bound, to bound the replacement's row count polynomially and its logical depth polylogarithmically in the original T proof length. For each standard n, the finite-soundness lemma then gives an ordinary T proof of Con_T(n) of length polynomial in log(n+2). This contradicts the checked finite-incompleteness lower bound for large n.

Root accepts this chain on paper with the exact ordinary presentations and external consistency assumption stated above. The argument rules out the finite-formula saturation route based on B-provable NW, including existential replacement by unrelated proofs. It is stronger than the earlier tagged-spine example, which only obstructed the output of particular normalizers.

It does not rule out all Q machines, all polynomial-time unary proof synthesis, or replacement proofs of large logical depth. It supplies no190-state machine and does not justify marking the overall goal complete or blocked. Any stronger all-machine impossibility claim needs another argument.
