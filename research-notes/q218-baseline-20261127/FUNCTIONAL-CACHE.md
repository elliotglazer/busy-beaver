# Canonical functional lemmas and bounded reuse

27 November 2026. Proposed quantitative repair of the retained ordinary-Q
functional compiler. Universal output closure and its instantiation conditions
have been checked independently on paper. This is not yet a full B correctness
theorem: finite native-library binding, exact scheduler implementation, and its
bounded invariant remain required. No machine or search-coverage claim follows.

## The context problem

Keeping prior closed derivations by row reference prevents copying them. It
does not itself bound the number of different recursive calls. In the retained
Value/VI/FI/TS/FS procedures, fresh output tuples and local reserves may differ
between uses of the same source subtree. Recomputing a whole helper for every
such context could restore branching with source depth.

Use canonical generic helpers instead. For each source key, choose canonical
fresh output variables outside the fixed whole-proof support W. Construct the
closed helper theorem, discharge every temporary assumption, and only then
universally close its output variables. A consumer alpha-freshens all local
binders and the universal output prefix away from its actual arguments, then
uses successive legal variable-UI steps. Paid alpha comparisons align bound
local names with the consumer's specified reserve.

Do not generalize while a temporary hypothesis remains open. Do not rename a
varying free variable under the name of a reserve bridge. Every such variable
must be a quantified parameter or part of the key.

## Exact exported supports

The contracts are those in section5 of the retained
ordinary-q-functional-compiler/pra-ordinary-q-functional-compiler-v2.txt.
Relative to its one fixed W, the required keys and varying output parameters are:

| Key | Universally closed output coordinates |
| --- | --- |
| Value(t) | The two pairs z,w |
| VI(t,x) | The three pairs r,s,z |
| FI(B,x) | The two pairs r,s |
| TS(t,u,x) | The two pairs r,z |
| FS(t,B,x) | The pair r |

The interpretation parameter a and original source coordinates X_i stay fixed.
The source variable x, including absent-x cases, is retained in the key where
shown. Original coordinate X_x is in W even when absent from a term. Source
labels remain ordinary natural labels, including zero at the ordinary-Q input;
the source compiler's positive coordinate injection is retained unchanged.

The support proof in source section1 gives free variables of Val(t,z) only
among a,z and coordinates of FV(t); tau(B) has only a and coordinates of FV(B).
For TS and FS, H=Val_t(r) is at the original assignment and is never substituted.
Its original X_x remains fixed when t contains x. Child witness tuples are
bound or eliminated in exported contracts. Local reserve changes affect bound
names, not additional unlisted free coordinates. Actual calls must still pass
the original output-freshness checks.

All five helper families therefore have at most six quantified output
coordinates. Different actual tuples do not require new recursive helper
proofs. Instantiation and bound-name alignment use the separately constructed
legal/capture-safe UI and Alpha/Norm procedures from this directory.

## An explicit finite forest bound

Let n bound the total explicit accepted original proof, including its term,
formula, label, and annotation data. There are at most n original subterms and
at most n source labels. An intentionally generous auxiliary forest includes
every original term and every one-step u[t/x] for original t,u and x. There are
at most n^3 such triples, each substitution has at most O(n^2) nodes, and taking
all rooted subtrees adds no more than O(n^5) node occurrences.

This is a counting bound, not an instruction to enumerate an n^5 forest when
fewer keys are requested. The actual compiler can request keys lazily and keep
their canonical entries. The source phase order is essential:

    Value -> VI -> FI -> TS -> FS -> UI -> source rows.

TS descends through original u, FS through original B. They do not recursively
feed substituted outputs into a new TS/FS round. Their additional Value calls
are on t or the stated one-step substituted terms. Thus the retained recursion
does not create an iterated substitution forest of unbounded rank. Value keys
and their x-indexed variants have a conservative O(n^6) cardinality bound;
the actual TS/FS requests have smaller original-syntax key bounds. These loose
bounds suffice to distinguish polynomial key growth from depth branching.

Each fixed local logical construction must also be made polynomial: use fixed
Boolean templates and explicit conjunction projection/reassembly, not the old
generic truth-table enumeration for an unbounded list of guard atoms. Temporary
assumptions are represented by a bounded number of formula parameters per
local branch. Reuse closed child lemmas; do not rerun deduction on their entire
prior derivations. The final coordinate-guard discharge is a separate linear
loop over the source label set.

## What remains

The forest argument does not certify an implementation merely labelled with
these keys. The exact scheduler must preserve the displayed support, literal
endpoints, original ordinary verifier, and source phase order. The33 fixed
graph/equality/Q suppliers plus nonemptiness must be rebound to the new native
syntax and the exact new calculus. The finite native guard-DAG check is still
open. After those steps, an explicit polynomial trace and bounded syntactic
invariant can support a B proof; primitive recursiveness of the old compiler
alone does not supply it. Even that compiler theorem would not prove that a
fixed blank machine finds a refutation within polynomial time in ordinary
refutation length.
