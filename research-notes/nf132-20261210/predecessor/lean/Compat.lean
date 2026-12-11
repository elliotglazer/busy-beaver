import Std
notation "ℕ" => Nat
class Fact (p : Prop) : Prop where
  out : p
noncomputable def Classical.arbitrary (V : Type) [Nonempty V] : V :=
  Classical.choice (inferInstance : Nonempty V)
theorem not_forall_not {V : Type} {p : V → Prop} : (¬∀ x, ¬p x) ↔ ∃ x, p x := by
  exact ⟨fun h => Classical.byContradiction fun n => h (fun x a => n ⟨x,a⟩),
    fun ⟨x,a⟩ k => k x a⟩
namespace Function
variable {V : Type}
def update (ρ : Nat → V) (i : Nat) (x : V) : Nat → V := fun j => if j=i then x else ρ j
theorem update_apply (ρ : Nat → V) (i : Nat) (x : V) (j : Nat) :
    update ρ i x j = if j=i then x else ρ j := rfl
@[simp] theorem update_self (i : Nat) (x : V) (ρ : Nat → V) :
    update ρ i x i = x := by simp [update]
@[simp] theorem update_of_ne {i j : Nat} (h : j ≠ i) (x : V) (ρ : Nat → V) :
    update ρ i x j = ρ j := by simp [update,h]
end Function
