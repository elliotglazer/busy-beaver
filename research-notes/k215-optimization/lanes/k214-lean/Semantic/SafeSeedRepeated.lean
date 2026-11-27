module
public import Champion.K214.Semantic.SafeSeedSemantics

/-!
The coincident-input/output case of K214's safe-negative seed.
Source: k214-conventional-calibration.txt, lines 171-182. Empty sets and
singletons provide the container. The private label remains distinct from
the repeated role; the matrix is unchanged and independent of that label.
-/

@[expose] public section
namespace K214.SafeSeed

open SetTheory.BusyBeaver.ZFC.Tarski
open SafeSeedLogic

universe u
variable {V : Type u}

private theorem update_shadow (e : Nat → V) (i : Nat) (x y : V) :
    update (update e i x) i y = update e i y := by
  funext n
  by_cases h : n = i <;> simp [update, h]

/-- Repeated roles discard the input value and retain the output value. -/
theorem matrix_repeated (mem : V → V → Prop) (e : Nat → V) (r : Nat)
    (m : NF) (x y : V) :
    matrix mem e r r m x y ↔ Sat mem (update e r y) m := by
  simp only [matrix, update_shadow]

/-- The outer request binder overwrites any prior value of its role. -/
theorem request_repeated_update (mem : V → V → Prop) (E : Nat → V)
    (r c : Nat) (m : NF) (x : V) :
    Sat mem (update E r x) (requestFormula r c m) ↔
      Sat mem E (requestFormula r c m) := by
  simp only [requestFormula, Sat, update_shadow]

/-- Sub(r,r,c) is true, and the response is the same repeated-role request. -/
theorem response_repeated (mem : V → V → Prop) (E : Nat → V)
    (r c : Nat) (m : NF) :
    Sat mem E (responseFormula r r c m) ↔ Sat mem E (requestFormula r c m) := by
  constructor
  · intro h
    have hs : Sat mem (update E r (E r)) (subFormula r r c) := by
      intro w hw
      exact hw
    exact (request_repeated_update mem E r c m (E r)).mp (h (E r) hs)
  · intro h x _hx
    exact (request_repeated_update mem E r c m x).mpr h

variable (mem : V → V → Prop) (m : NF) (c : Nat)
variable (hm : ∀ e1 e2 : Nat → V, (∀ n, n ≠ c → e1 n = e2 n) →
  (Sat mem e1 m ↔ Sat mem e2 m))
include hm

/-- The repeated-role request is the exact unary request in the source. -/
theorem sat_request_repeated (e : Nat → V) (r : Nat) (hcr : c ≠ r) (C : V) :
    Sat mem (update e c C) (requestFormula r c m) ↔
      ∀ y, (∀ z, mem z C → Sat mem (update e r z) m) → Sat mem (update e r y) m := by
  simpa only [NegativeRequest, matrix, update_shadow] using
    (sat_request_root mem m c hm e r r hcr C)

/-- The counterexample matrix value survives both repeated role updates. -/
theorem sat_repeated_matrix (e : Nat → V) (r : Nat) (C y x : V) :
    Sat mem (update (update (update e c C) r y) r x) m ↔
      Sat mem (update e r x) m := by
  rw [update_shadow]
  exact (sat_matrix_root mem m c hm e r r C x).trans
    (matrix_repeated mem e r m (e r) x)

/-- Empty sets and singletons suffice for every coincident-role safe seed. -/
theorem sat_seed_repeated (e : Nat → V) (r : Nat) (hcr : c ≠ r)
    (hempty : ∃ C : V, ∀ y, ¬ mem y C)
    (hsingleton : ∀ z : V, ∃ C : V, ∀ y, mem y C ↔ y = z) :
    Sat mem e (seedFormula r r c m) := by
  classical
  by_cases hall : ∀ z : V, Sat mem (update e r z) m
  · obtain ⟨C, hC⟩ := hempty
    have hRequest : Sat mem (update e c C) (requestFormula r c m) :=
      (sat_request_repeated mem m c hm e r hcr C).mpr (fun y _ => hall y)
    have hClosure : Sat mem (update e c C) (closureFormula r r c m) := by
      intro y hy
      have hyC : mem y C := by simpa [Sat, update, hcr] using hy
      exact False.elim (hC y hyC)
    intro h
    exact h C hClosure hRequest
  · have hex : ∃ z : V, ¬ Sat mem (update e r z) m := by
      apply Classical.byContradiction
      intro hn
      apply hall
      intro z
      apply Classical.byContradiction
      intro hz
      exact hn ⟨z, hz⟩
    obtain ⟨z, hz⟩ := hex
    obtain ⟨C, hC⟩ := hsingleton z
    have hzC : mem z C := (hC z).mpr rfl
    have hRequest : Sat mem (update e c C) (requestFormula r c m) := by
      apply (sat_request_repeated mem m c hm e r hcr C).mpr
      intro y hAll
      exact False.elim (hz (hAll z hzC))
    have hClosure : Sat mem (update e c C) (closureFormula r r c m) := by
      intro y _hy hAll
      have hAtY : Sat mem (update (update e c C) r y) (requestFormula r c m) :=
        (request_repeated_update mem (update e c C) r c m y).mpr hRequest
      have hAtZ : Sat mem (update (update (update e c C) r y) r z)
          (requestFormula r c m) :=
        (request_repeated_update mem (update (update e c C) r y) r c m z).mpr hAtY
      have hResponse : Sat mem (update (update (update e c C) r y) r z)
          (responseFormula r r c m) :=
        (response_repeated mem (update (update (update e c C) r y) r z) r c m).mpr hAtZ
      exact hz ((sat_repeated_matrix mem m c hm e r C y z).mp (hAll z hResponse))
    intro h
    exact h C hClosure hRequest

end K214.SafeSeed
