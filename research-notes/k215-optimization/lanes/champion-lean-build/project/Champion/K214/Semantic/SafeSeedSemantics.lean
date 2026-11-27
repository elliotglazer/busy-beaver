module
public import Champion.K214.Semantic.SafeSeedEnvironment

/-!
K214's full safe-negative seed semantics for distinct role labels.
Source: generalized-safe-seed.txt, lines 27-100. The arbitrary matrix is
independent of the fixed private label c. The repeated-role case remains
separate; no equality, irreflexivity or other set-theoretic axiom is used.
-/

@[expose] public section
namespace K214.SafeSeed

open SetTheory.BusyBeaver.ZFC.Tarski
open SetTheory.BusyBeaver.ZFC.KSeed222 (SeedProp)
open SafeSeedLogic

universe u
variable {V : Type u}

private theorem update_overwrite (e : Nat → V) (i : Nat) (x y : V) :
    update (update e i x) i y = update e i y := by
  funext n
  by_cases h : n = i <;> simp [update, h]

private theorem normalize_request (mem : V → V → Prop) (m : NF)
    (E : Nat → V) (b c : Nat) (C : V) (B : V → Prop)
    (hcb : c ≠ b) (hC : E c = C)
    (hB : ∀ y, Sat mem (update E b y) m ↔ B y) :
    Sat mem E (requestFormula b c m) ↔
      ∀ y, (∀ z, mem z C → B z) → B y := by
  have hc (z : V) : update E b z c = C := by
    rw [update_other E z hcb, hC]
  simp only [requestFormula, Sat, update_overwrite, update_same, hc, hB]

variable (mem : V → V → Prop) (m : NF) (c : Nat)
variable (hm : ∀ e1 e2 : Nat → V, (∀ n, n ≠ c → e1 n = e2 n) →
  (Sat mem e1 m ↔ Sat mem e2 m))
include hm

/-- Normalize the request at the root input, preserving the container C. -/
theorem sat_request_root (e : Nat → V) (a b : Nat) (hcb : c ≠ b) (C : V) :
    Sat mem (update e c C) (requestFormula b c m) ↔
      NegativeRequest mem (matrix mem e a b m) C (e a) := by
  exact normalize_request mem m (update e c C) b c C
    (fun y => matrix mem e a b m (e a) y) hcb (update_same e c C)
    (sat_matrix_root mem m c hm e a b C)

/-- Normalize the request inside both input binders of the closure. -/
theorem sat_request_inner (e : Nat → V) (a b : Nat)
    (hca : c ≠ a) (hcb : c ≠ b) (C x y v : V) :
    Sat mem (update (update (update (update e c C) b y) a x) a v)
      (requestFormula b c m) ↔
      NegativeRequest mem (matrix mem e a b m) C v := by
  apply normalize_request mem m _ b c C (fun z => matrix mem e a b m v z) hcb
  · simp [update, hca, hcb]
  · exact sat_matrix_inner mem m c hm e a b C x y v

/-- The response asks for requests of all subsets of the current output y. -/
theorem sat_response (e : Nat → V) (a b : Nat)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (C x y : V) :
    Sat mem (update (update (update e c C) b y) a x)
      (responseFormula a b c m) ↔
      ∀ v, Subset mem v y → NegativeRequest mem (matrix mem e a b m) C v := by
  constructor
  · intro h v hv
    exact (sat_request_inner mem m c hm e a b hca hcb C x y v).mp
      (h v ((sat_subFormula mem e a b c hab hca hcb C x y v).mpr hv))
  · intro h v hv
    exact (sat_request_inner mem m c hm e a b hca hcb C x y v).mpr
      (h v ((sat_subFormula mem e a b c hab hca hcb C x y v).mp hv))

/-- The named negative closure is the normalized predicate closure. -/
theorem sat_closure (e : Nat → V) (a b : Nat)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (C : V) :
    Sat mem (update e c C) (closureFormula a b c m) ↔
      NegativeClosure mem (matrix mem e a b m) C := by
  constructor
  · intro h y hy hAll
    apply h y (by simpa [Sat, update, hcb] using hy)
    intro x hx
    exact (sat_matrix_outer mem m c hm e a b hab C x y).mpr
      (hAll x ((sat_response mem m c hm e a b hab hca hcb C x y).mp hx))
  · intro h y hy hAll
    apply h y (by simpa [Sat, update, hcb] using hy)
    intro x hx
    exact (sat_matrix_outer mem m c hm e a b hab C x y).mp
      (hAll x ((sat_response mem m c hm e a b hab hca hcb C x y).mpr hx))

/-- Full named safe-seed equivalence at the original private binder c. -/
theorem sat_seed_iff (e : Nat → V) (a b : Nat)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    Sat mem e (seedFormula a b c m) ↔
      SeedProp mem (fun x y => ¬ Sat mem (update (update e a x) b y) m) (e a) := by
  have hnorm : Sat mem e (seedFormula a b c m) ↔
      NegativeSeed mem (matrix mem e a b m) (e a) := by
    constructor
    · intro h hAll
      apply h
      intro C hClosure hRequest
      exact hAll C ((sat_closure mem m c hm e a b hab hca hcb C).mp hClosure)
        ((sat_request_root mem m c hm e a b hcb C).mp hRequest)
    · intro h hAll
      apply h
      intro C hClosure hRequest
      exact hAll C ((sat_closure mem m c hm e a b hab hca hcb C).mpr hClosure)
        ((sat_request_root mem m c hm e a b hcb C).mpr hRequest)
  exact hnorm.trans (negativeSeed_iff_seedProp mem (matrix mem e a b m) (e a))

end K214.SafeSeed
