# Addendum: implemented finite GEN countermodel family

Independent review, 2026-11-27. Companion to CLAUSE-ELIMINATION-REVIEW-v1.md;
the earlier review and receipt remain unchanged.

Reviewed elimination_models.py SHA256
47067cad009940f5c8f4923a532fa1c77439553358d5d05aa4c8b1c3468ea1cd.
Its imported projector remains 7bbfd51b5f44f7c11db8d1dff606faf8d3bb2a0031e8bbcba3df5bcfc9a51a71.

The additive implementation now returns the previously described stationary
model family. one_model adds a negative query unit when requested, records each
elimination bucket and reconstructs an assignment in reverse order. Empty
resolvents cause immediate failure; two contrary forced values cannot coexist
after satisfiable elimination. Adding one unit creates no new primal edge, so
this reconstruction uses the original width bound.

family first reaches the same exact GEN fixed point as the projector. It returns
one model and one falsifier for each distinct body of a still-absent eligible GEN
shell. Duplicate bodies reuse a model. The number of assignments is at most the
number of eligible GEN edges plus one. Every assignment covers exactly the paid
variables and satisfies all final seeds. None is returned if contradiction is
already found.

The new portable checker check_elimination_models_independent.py passed:
- all 3,072 combinations of two-atom CNFs, both variable orders, and optional
  negative query, compared to independent truth tables;
- four nontrivial GEN chains, comparing the entire final unit fixed point and
  returned countermodel family with an independent truth-table iteration.

The receipts are in elimination-models-independent.json. This closes the earlier
specific implementation omission for finite model recovery. It does not prove
the unary dictionary/boundary coverage hypothesis, provide a new TM transition
table, or change the ordinary-Q/literal-history endpoint.
