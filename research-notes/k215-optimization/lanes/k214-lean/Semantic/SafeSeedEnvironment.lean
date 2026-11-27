module
public import Champion.K214.Semantic.SafeSeedLogic

/-!
The exact named formulas and environment substitutions for K214's safe seed.
Source: generalized-safe-seed.txt, lines 27-67. The private label c is kept
fixed, including inside the subset formula where it temporarily shadows the
container coordinate. The repeated-role seed case is a separate obligation.
-/

@[expose] public section
namespace K214.SafeSeed

open SetTheory.BusyBeaver.ZFC.Tarski

/-- Subset, with c locally bound only in this subformula. -/
def subFormula (a b c : Nat) : NF :=
  .all c (.imp (.rel c a) (.rel c b))

/-- The repeated output binder is intentional. -/
def requestFormula (b c : Nat) (m : NF) : NF :=
  .all b (.imp (.all b (.imp (.rel b c) m)) m)

/-- Requests for every subset of the current output. -/
def responseFormula (a b c : Nat) (m : NF) : NF :=
  .all a (.imp (subFormula a b c) (requestFormula b c m))

/-- The negative closure clause, with a repeated input binder in the response. -/
def closureFormula (a b c : Nat) (m : NF) : NF :=
  .all b (.imp (.rel b c) (NF.neg (.all a (.imp (responseFormula a b c m) m))))

/-- The full safe-negative seed; the private binder remains c. -/
def seedFormula (a b c : Nat) (m : NF) : NF :=
  NF.neg (.all c (.imp (closureFormula a b c m) (NF.neg (requestFormula b c m))))

universe u
variable {V : Type u}

/-- The source matrix B(x,y), with input updated before output. -/
def matrix (mem : V → V → Prop) (e : Nat → V) (a b : Nat) (m : NF)
    (x y : V) : Prop :=
  Sat mem (update (update e a x) b y) m

section Matrix

variable (mem : V → V → Prop) (m : NF) (c : Nat)
variable (hm : ∀ e1 e2 : Nat → V, (∀ n, n ≠ c → e1 n = e2 n) →
  (Sat mem e1 m ↔ Sat mem e2 m))
include hm

/-- Source line 60: the root request sees the original input value. -/
theorem sat_matrix_root (e : Nat → V) (a b : Nat) (C y : V) :
    Sat mem (update (update e c C) b y) m ↔ matrix mem e a b m (e a) y := by
  unfold matrix
  apply hm
  intro n hn
  by_cases hnb : n = b
  · simp [update, hnb, if_true]
  · by_cases hna : n = a
    · subst n
      simp [update, hnb, hn, if_false, if_true]
    · simp [update, hnb, hna, hn, if_false]

/-- Source line 61: the outer input binder follows the output binder. -/
theorem sat_matrix_outer (e : Nat → V) (a b : Nat) (hab : a ≠ b) (C x y : V) :
    Sat mem (update (update (update e c C) b y) a x) m ↔ matrix mem e a b m x y := by
  unfold matrix
  apply hm
  intro n hn
  by_cases hna : n = a
  · subst n
    simp [update, hab, if_false, if_true]
  · by_cases hnb : n = b
    · subst n
      simp [update, hna, if_false, if_true]
    · simp [update, hna, hnb, hn, if_false]

/-- Source line 62: inner updates overwrite both earlier input and output values. -/
theorem sat_matrix_inner (e : Nat → V) (a b : Nat) (C x y v z : V) :
    Sat mem (update (update (update (update (update e c C) b y) a x) a v) b z) m ↔
      matrix mem e a b m v z := by
  unfold matrix
  apply hm
  intro n hn
  by_cases hnb : n = b
  · simp [update, hnb, if_true]
  · by_cases hna : n = a
    · simp [update, hnb, hna, if_false, if_true]
    · simp [update, hnb, hna, hn, if_false]

end Matrix

/-- In Sub only, rebinding c gives the subset test and leaves the output y intact. -/
theorem sat_subFormula (mem : V → V → Prop) (e : Nat → V) (a b c : Nat)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (C x y v : V) :
    Sat mem (update (update (update (update e c C) b y) a x) a v)
      (subFormula a b c) ↔ SafeSeedLogic.Subset mem v y := by
  simp [subFormula, Sat, update, SafeSeedLogic.Subset,
    hab, hca, hcb, Ne.symm hab, Ne.symm hca, Ne.symm hcb, if_true, if_false]

end K214.SafeSeed
