# Numerical pointed-range K over RCA₀

For each arbitrary formula R(u,v) of the two-sorted language, including impredicative formulas with arbitrary free number/set parameters, take the universal parameter closure of

    ∀u₀,v₀ ∃C [
      (R(u₀,v₀) → v₀∈C)
      ∧ ∀z∈C ∃p R(p,z)
      ∧ ∀z∈C ∀u≤z ((∃v R(u,v)) → ∃w∈C R(u,w)) ].

The output variable C is absent from R. Z₂ proves the instance by forming C={v:∃u R(u,v)}. This uses one comprehension and does not select a witness as a function of u.

Conversely fix any requested comprehension matrix φ(n). Use

    R(u,v) ⇔ ∃n [(u=2n ∧ v=2n+2)
                 ∨ (u=2n+1 ∧ v=u ∧ φ(n))].

Choose u₀=0,v₀=2. The seed forces 2∈C. From any positive even z∈C, take u=z. Exactly one edge starts at this even number, ending at z+2, so z+2∈C. Induct in RCA₀ on the atomic formula 2n+2∈C with C as a parameter. This avoids induction on φ. If φ(n), the odd request u=2n+1 is available at z=2n+2 and has exactly one output, u. Thus 2n+1∈C. Conversely every member of C is in the range; the only possible edge ending at that odd number is the true-φ loop. Apply recursive comprehension to the atomic pullback 2n+1∈C. This gives the original full comprehension instance, with all parameters retained. Ordinary proof templates in both directions are primitive recursive in φ and the input proof. Ordinary full induction follows from full comprehension and set induction. The argument fails if K takes R only as a previously coded set rather than an unrestricted formula hole.

The closure test can be narrowed to u=z ∨ u+1=z. The lower proof uses only the current even location (conveyor) and its immediately preceding odd location (query). The upper proof with C the full range still works. Thus the compact neighbor-only schema too has exactly ordinary Z₂ consistency over the indicated base. This is a mathematical schema on a separately supplied arithmetic base, not a replacement for the base in the pure-membership emitter. No new machine count is assigned to it.
