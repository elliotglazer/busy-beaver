import Cryptids.Semantics.PA.Zf173.PAMBridge

open FirstOrder FirstOrder.Language
open ZfcIndependentTm.Sigma1
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
namespace Tick166

variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
noncomputable section

def B (t : A) := mPair t 0 + 1

theorem diagonal (t j : A) : B (t + j) = mPair t j + 1 + j := by
  unfold B mPair
  rw [add_zero]
  ring

theorem pairMin (t h : A) : mPair t 0 ≤ mPair t h := by
  refine ⟨mPair 0 h + t * h, ?_⟩
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [mul_add, mul_add, two_mul_mPair, two_mul_mPair, two_mul_mPair]
  ring

theorem Bupper (t h : A) : B t ≤ mPair t h + 1 :=
  add_le_add_pam (pairMin _ _) le_rfl

theorem Blower (t : A) : t+t+1 ≤ B t := by
  have e : mPair t 0 = t + mPair 0 t := by simp [mPair]
  unfold B
  rw [e]
  exact add_le_add_pam (add_le_add_pam le_rfl (le_mPair_right _ _)) le_rfl

theorem Bsucc (t : A) : t+1 ≤ B t :=
  le_trans (add_le_add_pam (le_add_right_pam t t) le_rfl) (Blower t)

theorem Ble (t : A) : t ≤ B t := le_trans (le_add_right_pam _ _) (Bsucc t)

theorem Breflect {a b : A} (h : B a ≤ B b) : a ≤ b := by
  by_contra hn
  have hab : b + 1 ≤ a := lt_of_not_ge hn
  obtain ⟨j, hj⟩ := hab
  have ha : a = b + (1+j) := by rw [← hj, add_assoc]
  rw [ha, diagonal] at h
  have lt : B b < mPair b (1+j) + 1 + (1+j) :=
    add_le_add_pam (Bupper _ _) (le_add_right_pam 1 j)
  exact (not_le_of_gt lt) h

theorem diagonalOne (p : A) :
    B (B (B p)) = (mPair (mPair (B p) 0) 1 + 1) + 1 :=
  diagonal (mPair (B p) 0) 1

theorem diagonalThree (z k : A) :
    B (B (B (z + k))) =
    (mPair (mPair (mPair z k) (k+1)) (k+2) + 1) + (k+2) := by
  have d (a i : A) : B (a + i) = mPair a i + (i + 1) := by
    rw [diagonal]; ring
  rw [d z k, d (mPair z k) (k+1), show k+1+1 = k+2 by ring, diagonal]

def Rel (b : A → A → Prop) := ∀ {f g : A → A}, DefinableFun1 A f → DefinableFun1 A g →
  Definable1 A (fun x => b (f x) (g x))

structure Clock (b : A → A → Prop) : Prop where
  defB : Rel b
  seed : b 6 0
  reload : ∀ c, b c 0 → b c c
  dec : ∀ c w, 0 < w → b c w → ∃ u, B u ≤ w ∧ b (c+1) u
  shift : ∀ c t, b c (B t) → b (c+1) t
  mp : ∀ c t, b c (mPair (mPair t 0) 1 + 1) → b (c+1) t
  ax : ∀ c z k, b c (mPair (mPair (mPair z k) (k+1)) (k+2) + 1) → b (c+1) z

omit [PAModel M] in
theorem dAdd {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => f x + g x) :=
  DefinableFun1.app2 DefinableFun2.add hf hg

omit [PAModel M] in
theorem dMul {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => f x * g x) :=
  DefinableFun1.app2 DefinableFun2.mul hf hg

omit [PAModel M] in
theorem dLe {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => f x ≤ g x) :=
  Definable1.le_funs hf hg

theorem dLt {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => f x < g x) :=
  Definable1.equiv (fun _ => (ltA_pam_iff _ _).symm) (Definable1.lt_funs hf hg)

theorem dAll {R : A → A → Prop}
    (h : Definable1 A (fun w => R (cFstA A w) (cSndA A w))) :
    Definable1 A (fun x => ∀ y : A, R x y) :=
  Definable1.all (Definable2.of_pair pam_models_PA h)

theorem dEx {R : A → A → Prop}
    (h : Definable1 A (fun w => R (cFstA A w) (cSndA A w))) :
    Definable1 A (fun x => ∃ y : A, R x y) :=
  Definable1.ex (Definable2.of_pair pam_models_PA h)

theorem dF : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst pam_models_PA
theorem dS : DefinableFun1 A (cSndA A) := pa_definableFun1_cSnd pam_models_PA

theorem ind {P : A → Prop} (d : Definable1 A P) (h : P 0)
    (s : ∀ t, P t → P (t+1)) : ∀ t, P t := by
  refine pa_induction pam_models_PA d h ?_
  intro t ih
  rw [succA_pam]
  exact s t ih

end
end Tick166
