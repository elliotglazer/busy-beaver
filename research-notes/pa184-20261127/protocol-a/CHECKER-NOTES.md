# Reading the upstream numerical verifier

Supplement to P03 in [INVENTORY.md](INVENTORY.md), 2026-11-27. This is a narrower combinatorial proof and a source-application note. It leaves open the ordinary-refutation transport in P01–P02 and the equivalence with the actual arithmetized vector decoder described at the end.

## The bounded verifier and its output lines

Fix any fuel f and bound b. Let T[0,i]=0 for all i≤b. At round j+1 compute T[j+1,i] for i=0,…,b from the preceding row. Unpair i as (tag,payload). Peel first components of the nested Cantor-paired payload in order a,b′,c,u. A tag checks that its remaining payload is zero after exactly its specified arity. Under the same convention [a] denotes p(a,0), and [a,b′] denotes p(a,p(b′,0)); zero arguments and collapsed all-zero tails require no special case. In the following display an absent match or zero-valued child gives entry 0. Successful output is always the computed formula plus one.

| Tag | Arguments, guards, and resulting formula |
|---|---|
| 0 | [A,i₁,i₂]. If T[j,i₁]=B+1 and T[j,i₂]=I(B,A)+1, emit A. |
| 1 | [v,i₁]. If T[j,i₁]=B+1, emit U(v,B). |
| 2 | [d,h]. Emit h₁(d,h). |
| 3 | [d,a,h]. Emit h₂(d,a,h). |
| 4 | [d,a,h]. Emit h₃ with H=h,D=d,A=a in manuscript notation. |
| 5 | [d,a,h]. Emit h₄ with H=h,D=d,A=a. |
| 6 | [d,h]. Emit h₅(d,h). |
| 7 | [d,a,h]. Emit h₆(d,a,h). |
| 8 | [d,a,h,u]. If u≤d emit ρ(d,a,h,u). |
| 9 | [a,b′,c]. If c≠a and c≠b′ emit F(a,b′,c). |
| Other | Always reject. |

**Lemma.** In PA, every nonzero cell T[j,i] gives a tagged line derivation of its output minus one as defined in the manuscript. This holds simultaneously for all i≤b and all rounds.

**Proof.** Traverse the rectangle with coordinates (j,i) in row-major order. Keep one append-only derivation list and one map from occupied cells to the index of a preceding line. Row zero requires no lines. At the next round reject a zero cell. For tags 2 through 9 append the indicated initial line. For tags 2 and 6 supply any fixed dummy A, e.g. zero, in the three-parameter encoding of the manuscript. All tests in the table then certify the recorded rule, including both forbidden-name tests for tag 9. For tag 0 insert an MP line referencing the two preceding-round line indices, with the antecedent B and consequent A already determined by the scalar equalities. For tag 1 insert a generalization line at v referencing the earlier row. In both cases child indices are components of a component of i, so are ≤i≤b. The fusion p(0,0)=0 never changes the preceding round and cannot create an unproved dependency cycle even when the child index equals the current tree index. Store the line index in the new map. There are at most f(b+1) appended lines. Simultaneous induction on these bounded loops, together with the list and pairing operations in §1 of the manuscript, verifies the construction in PA. If the requested cell is occupied, terminate after it; its mapped line can be the last derivation line by taking the prefix ending there. In particular T[f,b]=2 gives a derivation ending in formula 1. □

## Application status

At S01 the following literal definitions were inspected at PA196/ProofSources/PA196, independently of their proof correctness.

- Arithmetic/CheckerRule.lean, rule, mp, gen, leaf1,…,leaf8 and rawBundle, gives the tags and zero-tail tests above. Arithmetic/HeadGraphs.lean, head1Expr,…,head6Expr, rho8Expr and bundleExpr, gives the exact parameter order and transposed U.
- Arithmetic/Scalar.lean, eval, interprets the calls to the previous vector and the scalar expressions. Arithmetic/CheckerRows.lean, construction, appends the rule for index i to the partially computed vector. Arithmetic/Checker.lean, tableValue and verifyValue, starts with b+1 zeros, takes f rounds, and reads cell b for input code p(f,b).
- To apply this lemma literally to verifyValue in any model of PA, the bootstrapped HFS vector functions must implement zero repetition, append length, append lookup at the old length, persistence of earlier indices, and Cantor decode at all internal inputs. Upstream supplies proofs (including rows_length and rows_nth). This note does not reproduce the HFS representation proof. Once that exact application is discharged, the lemma supplies the converter from verifier value 2 at arbitrary internal fuel and bound to a line proof of formula 1. No interpretation of ordinary arithmetic inside the target calculus follows from this conversion.

The appendix table, command macros and source machine are unchanged by this analysis. Theorem 1 retains K and P.
