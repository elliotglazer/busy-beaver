module

public import PAGraph

/-! Every formula of first-order arithmetic pulls back to a definable set predicate.
    In particular quantifiers range over the entire quotient and arbitrary arithmetic
    parameters are permitted in an induction instance. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp

namespace Space
variable (M : Space)

theorem all_val (P : M.Num → Prop) : (∀ u : M.U, P (M.val u)) ↔ ∀ n, P n :=
  ⟨fun h n => (M.val_rep n) ▸ h (M.rep n), fun h u => h (M.val u)⟩

theorem df_formula (φ : Formula) {n : Nat} (ρ : Nat → Env M n → M.U)
    (hρ : ∀ i, Term (ρ i)) :
    DF (fun e => φ.sat M.arith (fun i => M.val (ρ i e))) := by
  induction φ generalizing n with
  | bot => exact DF.const False
  | eq t u =>
    refine DF.congr ?_ (fun _ => (M.out_eq _ _).symm)
    apply DF.ex
    exact (M.df_expr t (fun i e => ρ i e.trim) (fun i => (hρ i).up) .top).and
      (M.df_expr u (fun i e => ρ i e.trim) (fun i => (hρ i).up) .top)
  | imp φ ψ ih ik => exact (ih ρ hρ).imp (ik ρ hρ)
  | all x φ ih =>
    let σ (i : Nat) : Env M (n+1) → M.U :=
      if i = x then fun e => e.last else fun e => ρ i e.trim
    have hs : ∀ i, Term (σ i) := by
      intro i; unfold σ; split
      · exact .top
      exact (hρ i).up
    have he (e : Env M (n+1)) : (fun i => M.val (σ i e)) =
        upd (fun i => M.val (ρ i e.trim)) x (M.val e.last) := by
      funext i; by_cases h : i = x <;> simp [σ,upd,h]
    refine DF.congr (P := fun e => ∀ u : M.U,
      φ.sat M.arith (upd (fun i => M.val (ρ i e)) x (M.val u))) ?_ ?_
    · apply DF.all; exact (ih σ hs).congr (fun e => by rw [he])
    exact fun e => M.all_val (fun a => φ.sat M.arith (upd (fun i => M.val (ρ i e)) x a))

theorem df_instance (φ : Formula) (x : Nat) (ρ : Nat → M.Num) :
    Def1 M (fun u => φ.sat M.arith (upd ρ x (M.val u))) := by
  intro n t ht
  let σ (i : Nat) : Env M n → M.U := if i = x then t else fun _ => M.rep (ρ i)
  have hs : ∀ i, Term (σ i) := by
    intro i; unfold σ; split
    · exact ht
    exact .const _
  have he (e : Env M n) : (fun i => M.val (σ i e)) = upd ρ x (M.val (t e)) := by
    funext i; by_cases h : i = x <;> simp [σ,upd,h,M.val_rep]
  exact (M.df_formula φ σ hs).congr (fun e => by rw [he])

theorem peano : Peano M.arith where
  nz := M.succ_ne_zero
  inj := M.succ_inj
  add0 := M.add_zero
  addS := M.add_succ
  mul0 := M.mul_zero
  mulS := M.mul_succ
  induct := fun φ x ρ => M.num_induct (fun n => φ.sat M.arith (upd ρ x n)) (M.df_instance φ x ρ)

end Space

theorem arithmetic_of_set_consistency (h : ¬ND One.SetAx [] .bot) :
    ∃ A : Arith, Peano A := ⟨(universeOf h).arith,(universeOf h).peano⟩

#print axioms Space.df_formula
#print axioms Space.peano
#print axioms arithmetic_of_set_consistency
end ConjectureMachines.Zf173.Logic.PAInterp
