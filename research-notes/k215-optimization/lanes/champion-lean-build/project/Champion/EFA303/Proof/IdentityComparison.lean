module
public import Champion.EFA303.Proof.IdentityTransport
public import Champion.EFA303.Proof.IdentityAdapters
public import Champion.EFA303.Proof.HornRules

/-!
Reverse identity comparison by actual Horn-proof interpretation.
Source: identity25-raw-translation-source-proof.txt, Section 7.
Old row19 is interpreted as its three-premise proof operation, never as an
unproved current implication. The full proof classification retains all
zero, dummy and bridge cases before extracting the terminal equality.
-/

@[expose] public section
namespace EFA303.Proof.IdentityComparison
open Calculus
open HornErasure
open HornRules (Realizes realizes_equal realizes_mp)
open IdentityTransport

attribute [local irreducible] EFA303.Calculus.comp EFA303.Calculus.pairCode
  EFA303.Calculus.sumCode

/-- The relation interpreted at Horn leaves is actual current bare provability. -/
abbrev CurrentEquation (a b : Nat) : Prop := Nonempty (Bare (eqCode a b))

/-- Every old axiom is a valid operation on current equality proofs. -/
theorem old_axiom_realizes (a b c : Nat) {f : Nat} (h : f ∈ oldAxioms a b c) :
    Realizes CurrentEquation f := by
  simp only [oldAxioms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst f
  · refine ⟨(.equal (comp 17 (pairCode (pairCode 5 9) 0)) (pairCode 5 9)), rfl, ?_⟩
    exact ⟨IdentityAdapters.row10⟩
  · refine ⟨(.equal (comp (comp a b) c) (comp a (comp b c))), rfl, ?_⟩
    exact ⟨Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.head _))⟩
  · refine ⟨(.equal (comp a (pairCode 5 9)) a), rfl, ?_⟩
    exact ⟨IdentityAdapters.row1 a⟩
  · refine ⟨(.equal (comp 0 a) 0), rfl, ?_⟩
    exact ⟨Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩
  · refine ⟨(.equal (comp 5 (pairCode a b)) a), rfl, ?_⟩
    exact ⟨Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
  · refine ⟨(.equal (comp 9 (pairCode a b)) b), rfl, ?_⟩
    exact ⟨Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩
  · refine ⟨(.equal (comp (sumCode a b) (pairCode 0 (pairCode 5 9))) a), rfl, ?_⟩
    exact ⟨IdentityAdapters.row6 a b⟩
  · refine ⟨(.equal (comp (sumCode a b) (pairCode (comp 1 5) 9)) (comp 13 (pairCode (sumCode a b) b))), rfl, ?_⟩
    exact ⟨Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩
  · refine ⟨(.equal (comp 13 (pairCode (pairCode 5 9) 0)) (pairCode 5 9)), rfl, ?_⟩
    exact ⟨IdentityAdapters.row8⟩
  · refine ⟨(.equal (comp 13 (pairCode 5 (comp 1 9))) (comp 1 13)), rfl, ?_⟩
    exact ⟨Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩
  · refine ⟨(.equal (comp 17 (pairCode 0 (pairCode 5 9))) 0), rfl, ?_⟩
    exact ⟨IdentityAdapters.row11⟩
  · refine ⟨(.equal (comp 17 (pairCode (comp 1 5) (comp 1 9))) 17), rfl, ?_⟩
    exact ⟨Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))⟩
  · refine ⟨(.equal (comp 21 0) (comp 1 0)), rfl, ?_⟩
    exact ⟨Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))⟩
  · refine ⟨(.equal (comp 21 1) (comp 13 (pairCode 21 21))), rfl, ?_⟩
    exact ⟨Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))⟩
  · refine ⟨(.arrow c a (.arrow c b (.equal a b))), rfl, ?_⟩
    change CurrentEquation c a → CurrentEquation c b → CurrentEquation a b
    rintro ⟨d0⟩ ⟨d1⟩
    exact ⟨BareIdentity.commonOrigin d0 d1⟩
  · refine ⟨(.arrow a b (.equal (comp a c) (comp b c))), rfl, ?_⟩
    change CurrentEquation a b → CurrentEquation (comp a c) (comp b c)
    rintro ⟨d0⟩
    exact ⟨IdentityAdapters.compLeft d0 c⟩
  · refine ⟨(.arrow a b (.equal (comp c a) (comp c b))), rfl, ?_⟩
    change CurrentEquation a b → CurrentEquation (comp c a) (comp c b)
    rintro ⟨d0⟩
    exact ⟨IdentityAdapters.compRight c d0⟩
  · refine ⟨(.arrow (comp 5 a) (comp 5 b) (.arrow (comp 9 a) (comp 9 b) (.equal a b))), rfl, ?_⟩
    change CurrentEquation (comp 5 a) (comp 5 b) → CurrentEquation (comp 9 a) (comp 9 b) → CurrentEquation a b
    rintro ⟨d0⟩ ⟨d1⟩
    exact ⟨BareIdentity.pairExtensionality d0 d1⟩
  · refine ⟨(.arrow (comp a (pairCode 0 (pairCode 5 9))) (comp b (pairCode 0 (pairCode 5 9))) (.arrow (comp a (pairCode (comp 1 5) 9)) (comp c (pairCode 5 (pairCode a 9))) (.arrow (comp c (pairCode 5 (pairCode b 9))) (comp b (pairCode (comp 1 5) 9)) (.equal a b)))), rfl, ?_⟩
    change CurrentEquation (comp a (pairCode 0 (pairCode 5 9))) (comp b (pairCode 0 (pairCode 5 9))) → CurrentEquation (comp a (pairCode (comp 1 5) 9)) (comp c (pairCode 5 (pairCode a 9))) → CurrentEquation (comp c (pairCode 5 (pairCode b 9))) (comp b (pairCode (comp 1 5) 9)) → CurrentEquation a b
    rintro ⟨d0⟩ ⟨d1⟩ ⟨d2⟩
    exact ⟨IdentityAdapters.row19 a b c d0 d1 d2⟩

/-- Interpret every actual old AX/MP derivation, including partial implications. -/
theorem old_bare_realizes {f : Nat} (d : OldBare f) : Realizes CurrentEquation f := by
  induction d with
  | @«axiom» a b c f h => exact old_axiom_realizes a b c h
  | @mp a b da dm iha ihm => exact realizes_mp iha ihm

/-- Old equality consequences have the same raw endpoints in the current calculus. -/
theorem old_equality_to_current {a b : Nat} (d : OldBare (eqCode a b)) :
    Nonempty (Bare (eqCode a b)) :=
  realizes_equal (old_bare_realizes d)

/-- Every realized formula carries its explicit equality-ended Horn spine. -/
theorem realizes_is_horn {R : Nat → Nat → Prop} {f : Nat} (h : Realizes R f) :
    IsHorn f := by
  rcases h with ⟨s, hs, hh⟩
  exact ⟨s, hs⟩

/-- Full old proofs have only the five exact classes, with current equality evidence. -/
def Classified (f : Nat) : Prop :=
  f = 0 ∨ f = 2 ∨ Realizes CurrentEquation f ∨ f = bridge ∨
    (f = 1 ∧ CurrentEquation 0 (comp 1 0))

/-- Classification at an equality forces actual current bare provability. -/
theorem classified_equal {a b : Nat} (h : Classified (eqCode a b)) :
    CurrentEquation a b := by
  have hg := equal_ge_three a b
  rcases h with h0 | h2 | hr | hbr | h1
  · omega
  · omega
  · exact realizes_equal hr
  · exact False.elim (imp_ne_equal goal 1 a b hbr.symm)
  · omega

/-- An MP step applies a realized residual, or fires the exact terminal bridge. -/
theorem classified_mp {a b : Nat} (ha : Classified a)
    (hm : Classified (imp a b)) : Classified b := by
  rcases hm with h0 | h2 | hr | hbr | h1
  · obtain ⟨rfl, rfl⟩ := imp_zero h0
    exact Or.inl rfl
  · exact False.elim (imp_ne_two a b h2)
  · obtain ⟨⟨u, v, hav⟩, htail⟩ := horn_mp (realizes_is_horn hr)
    subst a
    have minor : CurrentEquation u v := classified_equal ha
    have realizedMinor : Realizes CurrentEquation (eqCode u v) :=
      ⟨.equal u v, rfl, minor⟩
    exact Or.inr (Or.inr (Or.inl (realizes_mp realizedMinor hr)))
  · obtain ⟨rfl, rfl⟩ := imp_injective hbr
    have hg : CurrentEquation 0 (comp 1 0) := classified_equal ha
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hg⟩)))
  · exact False.elim (imp_ne_one a b h1.1)

/-- Every supplied full old proof satisfies the five-class interpretation. -/
theorem old_full_classifies {f : Nat} (d : OldFull f) : Classified f := by
  induction d with
  | zero => exact Or.inl rfl
  | dummy => exact Or.inr (Or.inl rfl)
  | @«axiom» a b c f h =>
      exact Or.inr (Or.inr (Or.inl (old_axiom_realizes a b c h)))
  | bridge => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | @mp a b da dm iha ihm => exact classified_mp iha ihm

/-- An old terminal proof produces a current terminal proof without extra premises. -/
theorem old_target_to_current (d : OldFull 1) : Nonempty (Calculus.Derivation 1) := by
  have hd := old_full_classifies d
  rcases hd with h0 | h2 | hr | hbr | h1
  · omega
  · omega
  · exact False.elim (not_horn_one (realizes_is_horn hr))
  · exact False.elim (imp_ne_one goal 1 hbr.symm)
  · obtain ⟨dg⟩ := h1.2
    exact ⟨Calculus.Derivation.mp dg.toFull Calculus.Derivation.bridge⟩

/-- Complete refutation equivalence for the primitive versus composite identity. -/
theorem target_iff_old :
    Nonempty (Calculus.Derivation 1) ↔ Nonempty (OldFull 1) := by
  constructor
  · rintro ⟨d⟩
    exact ⟨targetToOld d⟩
  · rintro ⟨d⟩
    exact old_target_to_current d

end EFA303.Proof.IdentityComparison
