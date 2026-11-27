# Independent check of the dense-enumerator obstruction

19 November 2026. This reviews the root argument in review/q-dense-enumerator-obstruction.md. It does not replace the target by a restricted consistency notion.

Fix the exact bounded ordinary predicate Ref_G from ORDINARY-Q-CHECKER.md. Work externally with a model M of EFA plus existence of a Ref_G refutation, obtained using the cited Wilkie-Paris nonprovability result and first-order completeness. The ordinary standard consistency of Q makes the least refutation p_0 nonstandard. Put h=|p_0|+2 and

    I = {x in M: x<2^(h^n) for some positive standard n}.

The following checks support the argument.

1. The cut contains p_0 because p_0<2^h. Closure under addition and multiplication follows by increasing the standard n. For x,y<2^(h^n), smash satisfies x#y<=2^(h^(2n))<2^(h^(2n+1)), so I is also closed under smash.
2. Bounded formulas are absolute between the initial substructure I and M when their bounding functions are closed on I. A bounded induction failure with a counterexample in I would have a least counterexample below it in M, also in I. Hence I inherits I-Delta0; smash closure supplies Omega1.
3. For every fixed standard n, EFA proves the eventual inequality (|p|+2)^n<p. Thus h^n<p_0 for every standard n, so 2^(p_0) is above every defining bound of I.
4. The chosen Ref_G has bounded verification arrays controlled by fixed smash terms. Its graph is therefore absolute on I. Thus p_0 remains an ordinary refutation and remains least. The bounded exponentiation graph is also absolute; a witness to 2^(p_0) in I would have to equal M's witness, which lies outside I.

Consequently I models B and has an ordinary Q refutation, but no ordinary refutation p for which 2^p exists in I. This refutes the exact conditional resource statement, not just unconditional exponentiation totality.

For a numeric enumerator that tests candidates 1,2,... and whose accepted candidate c occurs at literal time N>=c, a dense history that implies existence of 2^N supplies too large a witness when c is an ordinary refutation. This rules out the full-B dense-history equivalence under the stated verified schedule/coding hypotheses.

## Feasible extraction variant

Suppose instead that Acc(c) has a B-total extractor F satisfying

    Acc(c) -> Ref_G(F(c)),
    |F(c)| <= a(|c|+1)^d

for fixed standard a,d. No forward translation into Acc is needed for this negative result.

In I, acceptance gives p_0<=F(c), hence h<=a(|c|+1)^d+2. If c<=h^m for any standard m, then |c|<=m|h| and

    h <= a(m|h|+2)^d+2.

EFA proves that this fails for all sufficiently large h, for each fixed standard a,d,m. It fails at the nonstandard h. Therefore every accepted c exceeds h^m for every standard m.

A dense history H in I is below 2^(h^m) for some standard m, so |H|<=h^m. But the assumed dense encoding requires |H|>=N>=c. This is a contradiction. The cut still has its original Ref_G refutation, so the proposed full-B equivalence fails even after any such feasible recoding of accepted candidates.

The assumptions on F matter: it is total in B, its extraction implication is B-verified, and the fixed polynomial bounds the bit length of its output. The proof does not assume that all true standard extraction functions meet those requirements.

## Scope

This independently confirms both versions of the root argument under its stated ordinary consistency and source-theorem assumptions. It applies to numeric exhaustive enumeration plus the specified dense-history growth. It does not prove a state lower bound or rule out every deterministic proof-search machine. It does not refute a succinct circuit-tableau predicate that does not imply exp(N), and does not authorize replacing the intended halting predicate by one.

Primary arithmetic source for the Wilkie-Paris nonprovability and bounded-arithmetic framework: Buss, First-Order Proof Theory of Arithmetic, section 4.3 and section 1.3, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf . The model and feasible-extractor arguments reviewed here are the root's derived arguments, not quoted theorems about Q218.
