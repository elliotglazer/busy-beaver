module
public import Champion.EFA303.Proof.FormulaIdentity
public import Champion.EFA303.Proof.HornErasure

/-!
Axiom and derivation translation from J25 to the old composite identity I459.
Source: identity25-raw-translation-source-proof.txt, Sections 1, 4, 5 and 6.
The old formulas use the same current four-tag numeric coding and the nineteen
retained rows. Only the literal schema identity changes; row5 stays absent.
-/

@[expose] public section
namespace EFA303.Proof.IdentityTransport
open Calculus
open RawIdentity
open FormulaIdentity
open HornErasure (Bare)

private theorem termMap_identity_composite : termMap 25 = pairCode 5 9 := by
  change termMap 25 = 459
  exact termMap_identity

private theorem formulaMap_bridge_literal :
    formulaMap (imp (eqCode 0 (comp 1 0)) 1) = imp (eqCode 0 (comp 1 0)) 1 :=
  formulaMap_bridge

-- Keep large encoded terms structural during list and proof elaboration.
attribute [local irreducible] EFA303.Calculus.comp EFA303.Calculus.pairCode
  EFA303.Calculus.sumCode

/-- The exact old nineteen rows, in the frozen list order, with identity P(5,9). -/
def oldAxioms (a b c : Nat) : List Nat :=
  [ (eqCode (comp 17 (pairCode (pairCode 5 9) 0)) (pairCode 5 9)),
    (eqCode (comp (comp a b) c) (comp a (comp b c))),
    (eqCode (comp a (pairCode 5 9)) a),
    (eqCode (comp 0 a) 0),
    (eqCode (comp 5 (pairCode a b)) a),
    (eqCode (comp 9 (pairCode a b)) b),
    (eqCode (comp (sumCode a b) (pairCode 0 (pairCode 5 9))) a),
    (eqCode (comp (sumCode a b) (pairCode (comp 1 5) 9)) (comp 13 (pairCode (sumCode a b) b))),
    (eqCode (comp 13 (pairCode (pairCode 5 9) 0)) (pairCode 5 9)),
    (eqCode (comp 13 (pairCode 5 (comp 1 9))) (comp 1 13)),
    (eqCode (comp 17 (pairCode 0 (pairCode 5 9))) 0),
    (eqCode (comp 17 (pairCode (comp 1 5) (comp 1 9))) 17),
    (eqCode (comp 21 0) (comp 1 0)),
    (eqCode (comp 21 1) (comp 13 (pairCode 21 21))),
    (imp (eqCode c a) (imp (eqCode c b) (eqCode a b))),
    (imp (eqCode a b) (eqCode (comp a c) (comp b c))),
    (imp (eqCode a b) (eqCode (comp c a) (comp c b))),
    (imp (eqCode (comp 5 a) (comp 5 b)) (imp (eqCode (comp 9 a) (comp 9 b)) (eqCode a b))),
    (imp (eqCode (comp a (pairCode 0 (pairCode 5 9))) (comp b (pairCode 0 (pairCode 5 9)))) (imp (eqCode (comp a (pairCode (comp 1 5) 9)) (comp c (pairCode 5 (pairCode a 9)))) (imp (eqCode (comp c (pairCode 5 (pairCode b 9))) (comp b (pairCode (comp 1 5) 9))) (eqCode a b)))) ]

/-- Bare AX/MP derivations for precisely the old nineteen formulas. -/
inductive OldBare : Nat → Type where
  | axiom (a b c : Nat) {f : Nat} : f ∈ oldAxioms a b c → OldBare f
  | mp {a b : Nat} : OldBare a → OldBare (imp a b) → OldBare b

/-- The old full calculus, with unchanged zero, dummy and terminal bridge. -/
inductive OldFull : Nat → Type where
  | zero : OldFull 0
  | dummy : OldFull 2
  | axiom (a b c : Nat) {f : Nat} : f ∈ oldAxioms a b c → OldFull f
  | bridge : OldFull (imp (eqCode 0 (comp 1 0)) 1)
  | mp {a b : Nat} : OldFull a → OldFull (imp a b) → OldFull b

/-- Translate all nineteen axiom instances at the original unrestricted parameters. -/
theorem mapped_axioms (a b c : Nat) :
    (axioms a b c).map formulaMap = oldAxioms (termMap a) (termMap b) (termMap c) := by
  simp only [axioms, oldAxioms, List.map_cons, List.map_nil,
    formulaMap_imp, formulaMap_equal, termMap_comp, termMap_pair, termMap_sum,
    termMap_zero, termMap_identity_composite,
    termMap_fixed_atom 1 (by decide) (by decide),
    termMap_fixed_atom 5 (by decide) (by decide),
    termMap_fixed_atom 9 (by decide) (by decide),
    termMap_fixed_atom 13 (by decide) (by decide),
    termMap_fixed_atom 17 (by decide) (by decide),
    termMap_fixed_atom 21 (by decide) (by decide)]

/-- Each actual axiom-membership witness maps to the corresponding old instance. -/
theorem axiom_mem_map (a b c : Nat) {f : Nat} (h : f ∈ axioms a b c) :
    formulaMap f ∈ oldAxioms (termMap a) (termMap b) (termMap c) := by
  have hm : formulaMap f ∈ (axioms a b c).map formulaMap := List.mem_map_of_mem h
  rw [mapped_axioms] at hm
  exact hm

/-- Direct recursion translates every bare proof, including partial Horn applications. -/
def bareToOld : {f : Nat} → Bare f → OldBare (formulaMap f)
  | _, .«axiom» a b c h =>
      OldBare.axiom (termMap a) (termMap b) (termMap c) (axiom_mem_map a b c h)
  | _, .mp (a := a) (b := b) da dm =>
      OldBare.mp (bareToOld da) ((formulaMap_imp a b) ▸ bareToOld dm)

/-- Direct recursion translates all full proofs without discarding malformed-code cases. -/
def fullToOld : {f : Nat} → Calculus.Derivation f → OldFull (formulaMap f)
  | _, .zero => formulaMap_zero.symm ▸ OldFull.zero
  | _, .dummy => formulaMap_two.symm ▸ OldFull.dummy
  | _, .«axiom» a b c h =>
      OldFull.axiom (termMap a) (termMap b) (termMap c) (axiom_mem_map a b c h)
  | _, .bridge => by
      have hb : formulaMap (imp (eqCode 0 (comp 1 0)) 1) =
          imp (eqCode 0 (comp 1 0)) 1 := by
        rw [formulaMap_imp, formulaMap_equal, termMap_comp, termMap_zero,
          termMap_fixed_atom 1 (by decide) (by decide), formulaMap_one]
      exact hb.symm ▸ OldFull.bridge
  | _, .mp (a := a) (b := b) da dm =>
      OldFull.mp (fullToOld da) ((formulaMap_imp a b) ▸ fullToOld dm)

/-- A current target1 derivation yields an actual old target1 derivation. -/
def targetToOld (d : Calculus.Derivation 1) : OldFull 1 :=
  formulaMap_one ▸ fullToOld d

end EFA303.Proof.IdentityTransport
