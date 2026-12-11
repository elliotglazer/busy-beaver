module

public import OneAdj
public import OneSep

/-! Every deduction in FOLCore's ordinary one-sort ND with empty set, adjunction
    and arbitrary separation yields a two-sort deduction of its singleton translation. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.One
open FOFormula Two

theorem lift_no_witness (φ : FOFormula) : (liftFO φ).hasFree 1 = false := by
  induction φ with
  | bot => rfl
  | eq a b => exact free_eq (obj a).ne1.symm (obj b).ne1.symm
  | mem => exact free_ex_self _ _
  | imp φ ψ ih ik => exact free_imp ih ik
  | all x φ ih => exact free_all (o x) ih

theorem SetAx.derive {Γ : List FOFormula} {φ : FOFormula} (h : SetAx φ) :
    Deriv Γ (liftFO φ) := by
  cases h with
  | empty h => exact One.empty (obj _) (obj _) (o_ne h)
  | adj h1 h2 h3 h4 h5 =>
    exact adjunction (obj _) (obj _) (obj _) (obj _) (o_ne h1) (o_ne h2) (o_ne h3)
      (o_ne h4) (o_ne h5)
  | sep h1 h2 h3 hf =>
    exact separation (obj _) (obj _) (obj _) (o_ne h1) (o_ne h2) (o_ne h3)
      (lift_form _) (lift_no_witness _) (lift_free hf)

/-- The generic proof translation needs only derivations of the translated source axioms. -/
theorem translate {Ax₁ : FOFormula → Prop}
    (ha : ∀ {φ}, Ax₁ φ → Deriv [] (liftFO φ))
    {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax₁ Γ φ) :
    Deriv (Γ.map liftFO) (liftFO φ) := by
  induction d with
  | ax h => exact (ha h).closed
  | hyp h => exact .hyp (lift_form _) (List.mem_map.mpr ⟨_,h,rfl⟩)
  | weaken h _ ih =>
    refine .weaken ?_ ih
    intro θ ht
    obtain ⟨ψ,hψ,rfl⟩ := List.mem_map.mp ht
    exact List.mem_map.mpr ⟨ψ,h _ hψ,rfl⟩
  | impI _ ih => exact .impI (lift_form _) ih
  | impE _ _ ih ik => exact .impE ih ik
  | efq => exact .efq (lift_form _)
  | dne => exact .dne (lift_form _)
  | allI hf _ ih =>
    refine .allI ?_ ih
    intro θ ht
    obtain ⟨ψ,hψ,rfl⟩ := List.mem_map.mp ht
    exact lift_free (hasFree_eq_false_of_usesVar (hf _ hψ))
  | @allE Γ x y φ _ hb _ ih =>
    rw [← lift_subst]
    exact .allE (same x y) (lift_bound hb) ih
  | allDist => exact .allDist (lift_form _) (lift_form _)
  | eqRefl => exact .eqRefl _
  | eqTrans => exact .eqTrans (same _ _) (same _ _)
  | eqMemL => exact belongs_left (obj _) (obj _) (obj _)
  | eqMemR => exact belongs_right (obj _) (obj _) (obj _)

theorem toTwo {Γ : List FOFormula} {φ : FOFormula} (d : ND SetAx Γ φ) :
    Deriv (Γ.map liftFO) (liftFO φ) :=
  translate (fun h => h.derive) d

theorem compile {Γ : List FOFormula} {φ : FOFormula} (d : ND SetAx Γ φ) :
    cGB2ProvL ((Γ.map liftFO).map tr) (tr (liftFO φ)) := (toTwo d).compile

theorem refutation (d : ND SetAx [] .bot) : OldCGB2Inconsistent := Two.refutation (toTwo d)

#print axioms SetAx.derive
#print axioms translate
#print axioms toTwo
#print axioms compile
#print axioms refutation
end ConjectureMachines.Zf173.Logic.One
