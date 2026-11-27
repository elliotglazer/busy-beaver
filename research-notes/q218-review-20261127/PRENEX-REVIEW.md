# Independent review of the restricted prenex-block argument

27 November 2026. This reviews the final PRENEX-BLOCKS.md and RAW-PROJECTION.md in q218-blocks-20261127, read in full from their exact absolute paths after the decoded-label correction. PRENEX-SOURCE-PINS.json records the independently checked hashes. This additive note is not part of the earlier MANIFEST-v2.json snapshot. This is an informal proof review, not an executable certificate or a new machine result.

I accept the scoped argument under the arithmetic, proof-coding and external consistency assumptions in B-PRESENTATION.md and REVIEW.md. It excludes the specified B-provable restricted replacement property. It does not exclude unrestricted Horn charts, arbitrary deterministic machines, or a machine of any particular state count.

## Exact restricted class

Fix one global constant h. C(a,0) consists of a chain of universal quantifiers and negations over a quantifier-free Boolean/arithmetic matrix. Negation is represented literally by I(A,F). Count maximal runs of binders with the same game owner after sign changes. A prefix has at most a such runs. The matrix may be a shared circuit and its arithmetic terms may be shared DAGs.

C(a,k+1) also permits one primitive implication or universal-quantifier layer over children in C(a,k). These classes are closed under formula subobjects. The finitely many logical axiom contexts and fixed EQ/Q heads have a common constant h. The theorem is not allowed to choose h from the size of each candidate proof.

For standard a,N,M, the proposed conclusion is a B proof that no terminal 49-rule Horn certificate exists over a typed acyclic object DAG with at most N nodes and at most M rows, all relevant formula nodes lying in C(a,h). The ordinary printed proof length is polynomial in a+log(N+2)+log(M+2). The constants may depend on the one fixed h and on the fixed arithmetic/proof presentations.

## Term valuation and the cap distinction

Shared arithmetic terms can have values with far more bits than their DAGs. A claim of uniformly feasible term evaluation would therefore be wrong. The argument instead uses a family of short proofs, one for each fixed standard cap N.

For arbitrary supplied D and finite assignment e, let Good(i) assert existence of a flat valuation list for the first min(i,nodeCount(D)) nodes. Nonterm nodes receive dummy values. A fixed B proof gives Good(0) and Good(i) implies Good(i+1): read already supplied child values, apply 0, successor, addition or multiplication, and append the resulting existing value.

The variable-length flat list codec is important. Its append graph has a polynomial bit bound in the supplied list and new value. It does not claim a bound polynomial in the original DAG when those values are huge. Length headers, field headers, shifts and lookups use only bounds available from the supplied operands.

For each standard j, externally derive the closed stride theorem

    forall i [Good(i) implies Good(i+2^j)].

The next stride uses the preceding theorem twice, at i and i+2^j, followed by arithmetic rewriting. Each binary numeral has O(j) symbols and each line contains only a fixed number of copies of the fixed Good formula. Earlier derivations are referred to by proof-line number. There is no induction axiom with Good as its induction formula. After O(log(N+2)) such stages the fixed-cap valuation statement follows with polynomial proof length.

This does not establish that B proves uniform totality for all N. The external proof family can exist without B proving the statements true uniformly. Confusing these assertions would invalidate the argument.

Once two tables are supplied, uniqueness and assignment agreement use bounded induction on the DAG indices, with table entries bounded by their supplied codes. Quantifier-free Boolean evaluation is then a bounded computation using the supplied term values. Its signed truth predicate J0 may existentially quantify the term table. Fixed-cap existence and uniqueness make J0 two-valued despite the possible magnitude of term values.

## Quantifier blocks and printed truth formulas

A block move supplies one coded finite list of natural values. Missing entries are zero; malformed inputs are treated as empty. The required coding laws split an existing list into head and tail, or prepend one supplied natural to one supplied tail. They do not assert that every nonstandard family of values has a code.

The assignment-update algorithm follows at most N explicit nodes. It has polynomial bit bounds in the actual DAG, assignment and move codes. Full-block and head-then-tail updates have the same lookup results, including when binders shadow earlier names. Numerical equality of assignment codes is unnecessary.

Next is a fixed deterministic operation on syntax, assignments and signs. It consumes one entire same-owner binder run and persists at a terminal matrix. Its state does not contain a term-valuation witness. Define

    J_(j+1)(s) = exists u forall v exists t [Next(s,u,v,t) and J_j(t)].

Only one copy of the preceding predicate occurs, so its ordinary printed syntax has polynomial size in j. Reverse the sign to swap the owner of the same syntactic run. The inductive complementarity and stability statements concern lower-rank residual states. Terminal complementarity uses the fixed-cap two-valued J0 lemma.

For a single outer quantifier, a same-owner remainder is handled by splitting the whole-block move. If the next owner differs, the body has one fewer block and the stability lemma applies. Negation changes sign; other implication cases within C(a,0) are quantifier-free. This yields the ordinary individual-quantifier and negation clauses without expanding every binder into a new semantic alternation.

A separate h-level evaluator H_h handles the fixed outer logical frames. It may duplicate its preceding predicate by a factor of two per frame. The factor 2^h is harmless precisely because h is one fixed global constant. The prefix laws on overlapping cases and frame stability give composition using the same H_h on immediate children throughout C(a,h).

## The decoded-label correction

A merely typed acyclic DAG need not be canonically interned. Different allocated O/L/R nodes can denote the same variable label. Consequently the draft's phrase that Ne means distinct label IDs needed correction.

Use decoded labels everywhere:

    decode(O)=0,
    decode(L(u))=2*decode(u)+1,
    decode(R(u))=2*decode(u)+2.

Ne means inequality of these decoded values. Assignment coordinates, updates, UI and GEN use the same values. Decoded labels have bit length at most their path length plus a fixed constant, so the explicit DAG pays for decoding. The Ne clauses remain sound by tag disjointness and constructor injectivity. This version includes the actual canonical charts and also handles repeated allocations correctly.

## Soundness and raw projection

The theorem interpretation is truth under every finite coded assignment. NT/NF express independence from one decoded coordinate. ST/SF express equality of values or truth after the indicated substitution. Supplied-table uniqueness and extensional assignment agreement justify the term cases. The reviewed single-binder clause and commuting distinct updates justify sf-Q. K, S, Peirce, EF, QK, V, UI, MP and GEN have their ordinary semantic proofs; the fixed EQ/Q heads are fixed arithmetic facts of B.

Let Phi(i) state that all retained rows before min(i,rowCount) have their semantic interpretation. Local correctness of the 49 clauses yields a fixed one-step implication. External binary doubling through O(log(M+2)) stages proves finite row soundness. No induction on the unbounded semantic Phi is used. Terminal Th(F) contradicts J0.

I reread the exact horn.py source. Every clause variable has a consistent expected label, term or formula role within its clause. Project each used raw object in those three roles, homomorphically at recognized constructors and to O, Z or F at wrong roots. The output has at most 3N+3 nodes and preserves the row references. The Ne derivation projects structurally; this does not assume arbitrary raw numerical inequalities survive a collapsing map.

The rank guard must apply to the formula-role projections of all used object nodes. One may instead guard the entire allocated pool, but unrelated unused nodes should not silently invalidate a claimed witness after pruning. A corollary phrased only in terms of axiom fillers additionally uses the earlier live-subobject lemma and the bounded ordinary-to-Horn construction. It does not follow merely from guarding a selected set of raw roots.

## Consequence and its limits

Suppose B proved that every ordinary Q refutation p yields some terminal certificate of this restricted kind with a bounded by a fixed polynomial in log(|p|+2). The verifier and class tests are bounded. Parikh then bounds witness bits polynomially in |p|, hence also N and M. Compose the fixed internal self-refutation-to-Q comparison. For each standard self-proof length n, the reviewed finite soundness family would give a proof of finite Con(B,n) of polylogarithmic length. This contradicts the positive-power lower bound in Pudlak's Theorem 3.1(1), under the stated consistency and presentation assumptions.

The argument allows the replacement to differ entirely from p. It is not a same-witness counting argument. Its fixed-exponent version can also exclude sufficiently small positive-power block-rank replacement bounds, by choosing a reciprocal power below the fixed finite-soundness and self-comparison exponents.

The unrestricted generator can print long alternating prefixes with short descriptions. Their syntactic availability does not prove refutation coverage, but it prevents applying this restricted-class theorem to the entire unrestricted portfolio without an additional rank bound. No new B-qualified machine or state count follows from this review.