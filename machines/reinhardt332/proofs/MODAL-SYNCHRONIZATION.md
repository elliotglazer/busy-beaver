# Qualified binary transport for the modal-4 machine

The 332-state machine includes the closed fresh-label guard and □h A→□h□h A for every code A and label h. The 340-state version also has an offdiagonal vacuity clause at binder 1. The argument here uses the 332-state version. It proves a numerical implication on the graph predicates built from its rotated transport rule. It uses the previously established four-seed translation and the donor's interpreted pure pointed-K fragment. [332-state receipt](../receipt.json) · Exact gate comparison · [Pure quotient proof](NUMERICAL-QUOTIENT.md)

## Modal facts

A2 gives a possible outcome at each i. Formally □i F→F follows from A2 and the necessitated F→¬E(h,i). Hence □i A→◇i A by normal modal logic. Modal 4 sends □i A to □i□i A, then seriality gives ◇i□i A, and A6 gives A. This proves reflexivity □i A→A. A6 also gives symmetry B→□i◇i B by contraposition, using the donor's double-negation elimination. Applied to B=◇i A it gives ◇i A→□i◇i◇i A. The dual of 4, lifted under □i, now proves **◇i A→□i◇i A**. This is the vacuity of every i-existential at i that the original gate lacked. The gate supplies 4 with H=i,D=A and A-input chosen distinct from both. The two uses of the letter A in this description mean the payload formula and the spare input register respectively.

A5 in both directions commutes adjacent universal binders. Duality also commutes the corresponding existential binders. To carry an assumption P across a chosen existential witness at i it suffices to have P→□i P. To discharge that witness towards a goal S it suffices to have S→□i S, by the donor's elimination rule. A fresh ordinary formula on high labels has these vacuities at the low roles.

## The two graph predicates

Use D for the donor's interpreted equality with a high probe. Reserve roles 0,1,2,3 and keep the labels of the ordinary variables a,b,c,d and the auxiliary probes elsewhere. Define

    J(a,c) = ◇1◇3(D(a,1) ∧ D(c,3) ∧ E33)
    L(b,d) = ◇2(D(b,2) ∧ ◇1(E21 ∧ ◇2(E22 ∧ D(2,d))))

The E21 test is the outward copy in the rotation. The two occurrences of ◇2 in L refer to the old second source and its output, in that order. This preserves the source qualification even if some arbitrary E22 values on other raw representatives are uncontrolled.

**L is vacuous at 1 and 3.** At 1 its inner ◇1 subformula has vacuity by S5. D(b,2) has vacuity at 1 because it uses only membership and has high probe. Conjunction and the outer ◇2 preserve this vacuity. At 3 each relevant D is vacuous, as are E21 and E22 by the closed guard at p=3. The connective and binder rules now propagate vacuity of L at 3. These two facts allow a fixed L(b,d) witness predicate to remain available through both binders of any separate J(a,c) hypothesis, regardless of its raw representatives.

**Both relations are total.** For J select a role-1 representative of a by A2 and E→D. A2 at (3,3) supplies the graph output in role 3. Choose a new high output c representing that role-3 result by A2 again. Move ◇c outside ◇3 and ◇1. The other conjuncts are vacuous at c, which permits pulling ◇c outside their conjunctions. Each conjunct held over a later witness uses its own vacuity: D(a,1) at 3 and c, and E33 at c. For L first select b's representative in role 2, use A2 at (2,1) for its qualified copy, then A2 at (2,2) for an output in the new role 2. Choose d as a high copy of that last value. Now pull ◇d out successively across the two nested tests and three existential binders. D(b,2), E21 and E22 are all vacuous at d. These are distinct-coordinate A5 commutations. No witness selection function is used.

## Comparing the two predicates

Fix an admitted pure binary quotient formula q. At high arguments it denotes the ordinary translation of q, with all fresh auxiliaries high. Its low representative in the gate is □0 p. The four-seed translation gives numerical equivalence with the corresponding pure quotient formula on roles 1 and 2. The latter has vacuity at 0, and S5 gives □0 p→p. Thus the outer □0 in the literal transport head preserves the intended formula.

1. Assume J(a,c), L(b,d), and q(a,b). Open J's two witnesses. L and the fixed high q(a,b) remain available by vacuity at 1 and 3. There are now D(a,1), D(c,3) and E33.
2. Use L's outer ◇2. All three preceding conjuncts are vacuous at 2. For E33 this uses C(2). Thus at the selected second source we have E33, D(a,1), D(b,2), and D(c,3). Pure substitution gives the old low matrix □0 p. The rest of L is the existential of precisely the qualifying E21 and E22 path that the gate universally quantifies.
3. Apply the rotated rule. Open L's ◇1 E21 witness with its continuation, then its ◇2 E22 witness with D(2,d). The rule supplies a box at each step, so normal modal modus ponens transfers its conclusion to the actual chosen witnesses. D(c,3) persists through both steps by membership vacuity. The last numeric conclusion is □1(E31→□0 p).
4. A2 gives ◇1 E31 in this context. At that witness E31 implies D(3,1). D(c,3) and D(2,d) persist through role 1. The last transported low matrix and pure substitution give q(c,d). The high conclusion has vacuity at 1,2,3. Eliminate the nested existential witnesses in reverse order. This proves

       J(a,c) ∧ L(b,d) ∧ q(a,b) → q(c,d).

All four-register equalities carried over the selected witnesses are donor D formulas built from membership. The argument requires no vacuity of E21 or E31 at their actual bound role 1.

Take equal arguments in the input equality test. For any two J outputs on a, choose one L(a,d) by totality. The common comparison implies that both outputs equal d. More generally an ordinary equality between distinct source representatives gives equality between their compared outputs. This proves functionality and input congruence. For arbitrary J(b,e) and L(b,d), the same comparison at input (b,b) gives D(e,d). Replace d by e in the comparison for arbitrary q. This is J–J preservation. Negating q yields reflection.

For any finite ordinary tuple choose a nested valid pair code t. The raw theory only needs the existence of a code for each pair of inputs; it can have several such codes. Each projection path Pᵢ(t,xᵢ) is a binary three-register relation and each fixed validity test is unary. By the established J–J transport, J(t) is valid and Pᵢ(J(t),J(xᵢ)) holds for each i. A pure formula on the original tuple becomes a unary predicate of t by evaluating its fixed projection paths. Thus its truth transfers to the image tuple and conversely. This argument uses uniqueness of the *decoded coordinates for a valid code*. It does not require uniqueness of the code for a tuple in the nonextensional raw universe. [Three-register construction](PROOF.md)

## What fails for the earlier modal interface

On the pure equality domain {0,1,2}, take the identity and the permutation interchanging 1 and 2. A role-1 state (x,y) is allowed if one of those two maps sends x to y. Two states are neighbors when a single map realizes both pairs. This gives symmetric successor neighborhoods that project onto the full domain. Other roles vary independently in ordinary Cartesian registers. The graph tests return the second state coordinate. Every binary pure comparison along an allowed rotate path succeeds, since the two source/image pairs are compatible with the same permutation. At (0,0), however, the J wrapper has two outputs for input 1. The role-1 relation is not transitive. Closing that component under transitivity adds eight ordered pairs that fail binary equality preservation. This example addresses only the inference from the rotated interface.

An exhaustive second test on a transitive component uses three representatives for two values. It varies the qualifying copy relation and independent G2 and G3 output sets at every source. Of 6,561 choices, 26 satisfy the raw binary equality and disequality transport requirements. Every one has a functional wrapped J. Eight retain extra uncontrolled G2 outputs on unqualified inputs, demonstrating why the auxiliary relation L includes its copy guard. [Executable tests](modal_rotation.py)

This proves the synchronization required for the rotated graph transport. The ordinary consistency calibration of the complete physical machine additionally uses the movement and induction clause, the marked set-theory interpretation, the compiler and finite proof translation.
