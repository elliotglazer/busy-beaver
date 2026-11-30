# R332 independent audit of the graph synchronization and progressive matrix

The pinned table has SHA-256 488604e8719bef9fc0d95be9c2618552f40817b1d19554108963f96430704373. I checked the role order against the literal outward rotation and the progressive formula against its generator. This note concerns the two derivations below.

## The independent output witnesses

Use the relations J and L in [the synchronization proof](MODAL-SYNCHRONIZATION.md). Copying the second source into role 2 preserves E33 by the restored vacuity at 2. After applying the rotation, only D(c,3) has to persist when roles 1 and 2 move. This formula uses membership with a fresh high probe, so both vacuities follow without further graph axioms. At the final role-1 copy E31 implies D(3,1). D(2,d) also persists there. Role 3 thus stays fixed for the whole qualified second-source path. The compared outputs c,d are high variables. All three vacuities needed to discharge the opened witnesses hold for the final ordinary high formula.

To compare two independent J witnesses use the same qualified L(a,d) for both. Its vacuity at 1 follows from the S5 law for its inner role-1 possibility, membership vacuity for the outer conjunct, and commutation with the outer role-2 possibility. Its vacuity at 3 uses C(3) for E21 and E22. Thus L survives either pair of J binders. There is no appeal to commuting a possibility past a box or to all E22 outputs agreeing on unqualified inputs. I find the stated synchronization valid for this gate.

## The progressive matrix with free argument 3

Write P(t) for the pure translated predicate on the quotient representing the desired marked-well-founded invariant. Choose its internal bound variables and external parameters high. Give its distinguished free argument the role 3 in P(3). If p is the numeric code of P(3), choose padding so p is distinct from all formula labels and all low roles. Select all auxiliary proof labels after p. The literal progressive formula is

    □3(H3 → P(3))
    H3 = □p(E(3,p) → □3(M(3,p) → P(3))).

Here the innermost role 3 is a predecessor, while the holder p is a copy of the outer role 3. A concrete way to use it is to prove, for a fresh high w, the following two implications in order.

1. From □3(M(3,p) → P(3)) and M(w,p), choose a role-3 copy by A2(w,3). Raw membership is vacuous at 3 in M(w,p). At the copy E(w,3) the raw membership transport gives M(3,p); so the box gives P(3). E(w,3) gives interpreted equality D(w,3), by the donor's equality lemma with a high probe. Pure substitution gives P(w). This high conclusion is vacuous at 3, allowing witness discharge.
2. From H3 and M(w,3), use A2(3,p). M(w,3) is vacuous at p. At the selected copy E(3,p) the donor carries M(w,3) to M(w,p); H3 supplies the box in step 1. Conclude P(w) there, then discharge p by vacuity of P(w) at p.

This proves H3 → (M(w,3) → P(w)). H3 is vacuous at the fresh high w. Generalize the whole conditional M(w,3) → P(w) under the sole undischarged assumption H3. At this point one can use the ordinary pure progressive theorem at the current role-3 argument and generalize the result at 3. The required ordinary theorem must hold for raw membership predecessors relevant to P, a separate condition on the mathematical choice of P. This argument proves the numerical copy/binder part. It does not infer provability of that ordinary theorem from the syntactic shape of P.

The exact generator is price-any-marker.py. This audit gives paper derivations. An EFA proof-printer bound and a replay of the complete numerical bridge are separate checks.
