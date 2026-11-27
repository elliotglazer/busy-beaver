Guarded rho3 into the K bundle — bounded negative experiment
2026-11-12; source-level optimization, no accepted table changed.

Source baseline
---------------
Actual accepted K214 source: pa196-backend/pa-round2-0-0-h5swap.json,
SHA cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb.
Second equivalent assembly: pa-round2-1-0-h5swap.json,
SHA 4df58258db1c87b96a017505281748259544c3f9db822e3ac6b40272888d506a.
Both have196 DAG nodes,4363 primitive occurrences,depth37,max zero run6.
The accepted214 physical table uses additional proven local physical edits;
DAG count is not physical state count.

Exact proposed presentation
---------------------------
Use PA container-first atom W(s,x), meaning x belongs to s, Q(i,p) binderfirst
at the AST level (bodyfirst numeric encoding), E(a,b), I, and N.

Delta(a,b,c)=I(E(a,b),Q(c,E(a,b))).
V(a,b,c)=I(W(a,b),Q(c,W(a,b))).
C(a,b,c)=I(E(a,c),I(W(a,b),W(c,b))).

Delete standalone native PA head3, whose source is
I(W(a,b),I(E(a,c),W(c,b))), primitive interval[1085,1381).
Add C as a conjunct of the unchanged guarded bundle, for example
N(I(Delta,I(V,I(C,KS)))). Keep c!=a and c!=b exactly. The negative-safe KS
formula, matrix code, all other logical heads, dominated-rho8/read schedule,
and theorem/default conventions are unchanged.

The equality lane independently supplied the checked 502-node schematic
adapter and collision recovery: guarded-rho3-merge-result.json PASS, certificate
SHA92db7de969bd4e3a639a261e8dd29fe9ad66793b2080c5037e7943ea27574921.
Its linked ReverseFirst proof has7268 reachable nodes and zero rho3 leaves.
This is a same-theory complete-calculus presentation relative to that existing
reviewed derivation, not an unsupported weakening of membership congruence.
The changed AX stack has7 rather than8 emitted heads, so command-selector and
Shift calibration still require explicit reindexing in a complete source proof.

Experiments and exact checks
----------------------------
price.py: for each source layout, three placements of C among Delta/V and two
propositional shared-antecedent factorizations. Every candidate is parsed back
to the exact intended AST. All surviving instructions outside the two edits
have identical operations and correctly relocated control destinations. The
two independently implemented CFG resolvers agree on every whole source.

Plain variants: 204–205 DAG,4390 primitives,depth36–37,zero run6.
The extra27 primitives are the one additional implication constructor.

Factored variants combine C and V through their common membership antecedent:
  (A->B) and (A->D) iff A->(B and D),
where A=W(a,b), B=I(E(a,c),W(c,b)), D=Q(c,W(a,b)). This saves one80-instruction
atom emission but adds67 constructor/falsity instructions, saving13 overall
relative to the plain guarded bundle. Complete sources are4377 primitives,
but206 DAG,depth39–40,zero run6. A64-case propositional check covers both
conjunction orders and the surrounding Delta/KS bundle. No new arithmetic or
quantifier interpretation is required for this local factorization.

surgical.py: rehome the exact existing head3 primitive forest into each bundle
position; use its member-first antecedent order, which is propositionally
exchange-equivalent to C. Preserve all K-core instruction fragments and insert
only one I after the required subexpression. This checks4012–4014 unchanged
instructions per candidate and exact full bundle AST/CFG. Six layouts cost
202–204 DAG and4390 primitives, but maximum zero runs7–9. They are not admissible
under the current canonical leaf-entry guards without further restructuring.

One bounded literal allocation
------------------------------
Input: pa-round2-0-0-h5swap-plain-CDV.json
SHA ff73ecc19ababdad67d769ee33d4689d8b3854d37c9d0d3d9d6e320553d2dafa.
Command: integration/allocate_pa196.py --source INPUT --output allocation-plain-CDV
  --engine physical-folds/pa196-normalized-runtime-rows.json --fresh30 --limit20.
Result: PREFIX_PASS,225 physical states;68 new decoder roles,113 retained roles
using104 old physical states. Solver time0.168s, no timeout.
Native table SHA bd8d6561273cecd4468941ef99a5f0631bf2d229de5edd737a0722533cdb36c5.

This is decoder-prefix binding only, not full symbolic execution, startup,
Lean/Rocq verification, or candidate acceptance. Because225 already loses to
accepted214 by11 states, no full runtime replay or speculative folding was run.
The constrained allocation is not a lower bound on all possible allocations.

Conclusion
----------
The mathematical presentation change is valid and recorded, but the measured
source sharing is worse. Removing a separately emitted head does not remove
its constructor work; placing it into the bundle adds a constructor and loses
existing tree-context sharing. No new smaller table or improvement is claimed.
Do not repeat this unchanged design without a specific new factoring or
physical-allocation argument.
