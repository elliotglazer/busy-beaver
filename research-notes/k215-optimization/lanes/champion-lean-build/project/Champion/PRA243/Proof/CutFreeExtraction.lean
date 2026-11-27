module

public import Champion.PRA243.Proof.SequentPropositionalRules
public import Foundation.FirstOrder.LK.CutFree

/-!
Finite expansion extraction by structural recursion on the actual LK proof.
The only source conditions are cut-freeness and membership of every conclusion
formula in the existential fragment. The output includes its proved validity.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Every occurrence in the sequent has an existential-only source formula. -/
def SequentFragment (Gamma : LK.Sequent L) : Prop :=
  ∀ A ∈ Gamma, ExistentialOnly L A

namespace SequentFragment

theorem side {Gamma : LK.Sequent L} {A : Proposition L}
    (h : SequentFragment (Gamma + Multiset.atom A)) : SequentFragment Gamma := by
  intro F hF
  exact h F (Multiset.mem_add.mpr (Or.inl hF))

theorem principal {Gamma : LK.Sequent L} {A : Proposition L}
    (h : SequentFragment (Gamma + Multiset.atom A)) : ExistentialOnly L A :=
  h A (Multiset.mem_add.mpr (Or.inr (Multiset.mem_atom_iff.mpr rfl)))

theorem adjoin {Gamma : LK.Sequent L} {A : Proposition L}
    (h : SequentFragment Gamma) (hA : ExistentialOnly L A) :
    SequentFragment (Gamma + Multiset.atom A) := by
  intro F hF
  rcases Multiset.mem_add.mp hF with hs | hp
  · exact h F hs
  · have heq : F = A := Multiset.mem_atom_iff.mp hp
    exact heq.symm ▸ hA

theorem adjoinTwo {Gamma : LK.Sequent L} {A B : Proposition L}
    (h : SequentFragment Gamma) (hA : ExistentialOnly L A) (hB : ExistentialOnly L B) :
    SequentFragment (Gamma + (Multiset.atom A + Multiset.atom B)) := by
  intro F hF
  rcases Multiset.mem_add.mp hF with hs | hp
  · exact h F hs
  · rcases Multiset.mem_add.mp hp with ha | hb
    · have heq : F = A := Multiset.mem_atom_iff.mp ha
      exact heq.symm ▸ hA
    · have heq : F = B := Multiset.mem_atom_iff.mp hb
      exact heq.symm ▸ hB

end SequentFragment

/--
Extract finite valid expansions of every conclusion occurrence. Recursion is
on the Type-valued derivation; fragment and cut-free proofs only justify the
recursive calls and rule out impossible constructors.
-/
def extract {Gamma : LK.Sequent L} [L.DecidableEq] (d : LK.Derivation Gamma) :
    d.IsCutFree → SequentFragment Gamma → SequentExpansion L Gamma :=
  match d with
  | .identity r ts => fun _ _ => SequentExpansion.identity r ts
  | .cut dp dn => fun hcut _ =>
      False.elim (LK.Derivation.IsCutFree.not_cut dp dn hcut)
  | .contraction d => fun hcut hfrag =>
      SequentExpansion.contractRule
        (extract d (LK.Derivation.isCutFree_contraction_iff.mp hcut)
          (SequentFragment.adjoinTwo (SequentFragment.side hfrag)
            (SequentFragment.principal hfrag) (SequentFragment.principal hfrag)))
  | .weakening (φ := A) d => fun hcut hfrag =>
      SequentExpansion.weaken
        (extract d (LK.Derivation.isCutFree_weakening_iff.mp hcut)
          (SequentFragment.side hfrag))
        A (SequentFragment.principal hfrag)
  | .verum => fun _ _ => SequentExpansion.verum
  | .or d => fun hcut hfrag =>
      SequentExpansion.orRule
        (extract d (LK.Derivation.isCutFree_or_iff.mp hcut)
          (SequentFragment.adjoinTwo (SequentFragment.side hfrag)
            (SequentFragment.principal hfrag).or_left
            (SequentFragment.principal hfrag).or_right))
  | .and dp dq => fun hcut hfrag =>
      SequentExpansion.andRule
        (extract dp (LK.Derivation.isCutFree_and_iff.mp hcut).1
          (SequentFragment.adjoin (SequentFragment.side hfrag)
            (SequentFragment.principal hfrag).and_left))
        (extract dq (LK.Derivation.isCutFree_and_iff.mp hcut).2
          (SequentFragment.adjoin (SequentFragment.side hfrag)
            (SequentFragment.principal hfrag).and_right))
  | .all _ => fun _ hfrag =>
      False.elim (SequentFragment.principal hfrag).all_false
  | .exs (t := t) d => fun hcut hfrag =>
      SequentExpansion.existsRule t (SequentFragment.principal hfrag).exs_body
        (extract d (LK.Derivation.isCutFree_exs_iff.mp hcut)
          (SequentFragment.adjoin (SequentFragment.side hfrag)
            (by simpa only [instantiate_eq_lk] using
              (SequentFragment.principal hfrag).exs_instance t)))
termination_by structural d

/-- The extracted finite context is valid at every original atomic valuation. -/
theorem extract_valid {Gamma : LK.Sequent L} [L.DecidableEq]
    (d : LK.Derivation Gamma) (hcut : d.IsCutFree) (hfrag : SequentFragment Gamma) :
    (extract d hcut hfrag).context.valid :=
  (extract d hcut hfrag).valid

end PRA243.Herbrand
