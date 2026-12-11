import Syntax

/-! The terms full and norm specialize WeakTester.lean and WeakCalibration.lean
from the lane's pinned nf177.zip. We use the beta proof from joint147/Syntax. -/
namespace Pass147
open NF188.Relabel NF188.Relabel.Syntax VariableMarker
namespace Calibration
variable {V : Type} (A : Basis V) (W C : V)
local infixl:70 " ⬝ " => A.app
local infixl:75 " ◆ " => Term.app

def body : Term := con .p ◆ lift (vr 1 ◆ vr 0) ◆ vr 0
def full := val A W (fun _ => W) (abs 0 (abs 0 body))

theorem full_law (f x : V) : full A W ⬝ f ⬝ x = diag A W (f ⬝ x) x := by
  change val A W _ (abs 0 _) ⬝ kpow A 0 f ⬝ kpow A 0 x = _
  rw [beta A W _ 0 (by decide), beta A W _ 0 (by decide)]
  simp only [body, val_lift, vr, con, val, valAtom, kpow, cons, diag]

def norm := A.B ⬝ A.K (A.B ⬝ A.K (W ⬝ A.K C)) ⬝ full A W

theorem norm_law (f x : V) : norm A W C ⬝ f ⬝ x = diag A W C (diag A W (f ⬝ x) x) := by
  simp only [norm, A.b_app, A.k_app, full_law, diag]

variable (off : ∀ x y : V, x ≠ y → diag A W x y = C) (on : ∀ x : V, diag A W x x ≠ C)
include off on

theorem weak_iff (x y : V) : diag A W x y = C ↔ x ≠ y :=
  ⟨fun e h => on y (h ▸ e), off x y⟩

theorem fixed (f x : V) :
    (norm A W C ⬝ f ⬝ x = C ↔ f ⬝ x = x) ∧
    (norm A W C ⬝ f ⬝ x = diag A W C C ↔ f ⬝ x ≠ x) := by
  rw [norm_law]
  by_cases h : f ⬝ x = x
  · rw [h, off C _ (on x).symm]
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨fun e => False.elim (on C e.symm), fun ne => False.elim (ne rfl)⟩⟩
  · rw [off _ _ h]
    exact ⟨⟨fun e => False.elim (on C e), fun e => False.elim (h e)⟩,
      ⟨fun _ => h, fun _ => rfl⟩⟩

theorem equality (x y : V) :
    (norm A W C ⬝ A.K x ⬝ y = C ↔ x = y) ∧
    (norm A W C ⬝ A.K x ⬝ y = diag A W C C ↔ x ≠ y) := by
  simpa only [A.k_app] using fixed A W C off on (A.K x) y

end Calibration
end Pass147
