# Swapping the two equality operands under the fresh box

The two logical conjuncts in the small gate are

    E(a,b) implies forall k E(b,a)
    M(a,b) implies forall k M(a,b)

with the existing guard k different from a,b. The marked atom in the CADJ law is E(y,t), where t is the universal probe and y is the distinguished point. This is the orientation of the original H2 witness, exists t E(y,t). The new equality conjunct is sound for literal identity in the arithmetic model.

Write diamond k for the dual of box k. From raw H2 and existential monotonicity, diamond k truth is provable for every k. Thus box k J implies diamond k J by normal modal logic: combine box k J with diamond k truth. If J is an atomic membership omitting k, MemVac gives J implies box k J. Monotonicity and H6 then give diamond k J implies diamond k box k J implies J. Consequently box k J implies J for any such J. This uses the modal heads only in the displayed directions.

Raw E(a,b) yields each forward incidence rewrite by H3 and H4. For a reverse rewrite choose k different from every name in the two incidence atoms. The swapped head yields box k E(b,a), and MemVac moves the membership premise under box k. The boxed forward rewrite with b,a gives a boxed membership conclusion. Eliminate this fresh box by the preceding argument. This proves pointwise bidirectional rewrites of both incidence slots under every raw E(a,b), including label coincidences.

Let B(a,b) denote the two universal biconditionals comparing incoming and outgoing membership, with a fresh probe k. E(a,b) implies box k E(b,a). From the pointwise forward and reverse rewrites just proved, E(b,a) implies each biconditional comparing incidences of b,a at k. Generalize these two closed implications at k and distribute inside the given box. Thus E(a,b) implies B(a,b) for every a,b and fresh k. This step uses the swapped head at the actual probe coordinate. It does not require a bare equality-vacuity instance.

The pure-membership compiler can now use B as its replacement guard. First recover the atomic specialization B(a,b) implies (M(a,z) iff M(b,z)) and the corresponding column direction. For a probe k distinct from a,b,z, the needed displayed biconditional at z is vacuous at k by structural membership vacuity. The quantifier-free biconditional at k can have k replaced by z under the appropriate edge E(z,k), since both membership rewrites are already available and no quantifier appears in that biconditional. Generalize this closed conditional at k and combine the universal conjunct of B with exists k E(z,k) by existsElim. Then lift conditional replacement under B through arbitrary membership-only formulas: B has its own structural membership vacuity at every fresh binder, so normal distribution and generalization handle the quantifier case. Raw H2 witnesses give B-witnesses via E implies B and the proved symmetry of B. This is the input to the pure-membership instantiation and alpha-conversion recipes.

Apply native-transport.md with the orientation P=E(y,t). The marker existence in its step 2 now follows verbatim from H2. Both incidence rewrites, E implies B, pure-membership specialization, and membership vacuity were just obtained. No step calls for an unquantified raw symmetry theorem. In the earlier compiler description, choose the B-guarded version for substitution beneath binders.

The fixed 108-operation word uses x=3, y=2, z=1, t=0. The released table is swapped216.tm. Native source enumeration for an arbitrary proof packet and formal composition with the physical machine remain separate obligations.
