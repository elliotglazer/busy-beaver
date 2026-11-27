module
public import Champion.K214.Semantic.NumericDecode

/-!
Exact numerical safe-seed gate and its semantic interpretation for K214.
The membership and quantifier fields use the pinned PA-backend orientation.
Source: pa196-calibration.txt, sections 1, 3 and 4; the coincident-role model
argument is k214-conventional-calibration.txt, lines 171-182.
-/

@[expose] public section
namespace K214.Numeric

open SetTheory.BusyBeaver.ZFC.Tarski
open SetTheory.BusyBeaver.ZFC.KSeed222 (SeedProp)
open PA196.Logic (wim wel wal weq wn eqVac memVac)

/-- Subset binds the private label locally. -/
def subCode (a b c : Nat) : Nat := wal c (wim (wel a c) (wel b c))

def requestCode (b c p : Nat) : Nat := wal b (wim (wal b (wim (wel c b) p)) p)

def responseCode (a b c p : Nat) : Nat :=
  wal a (wim (subCode a b c) (requestCode b c p))

def closureCode (a b c p : Nat) : Nat :=
  wal b (wim (wel c b) (wn (wal a (wim (responseCode a b c p) p))))

/-- The positive raw core is negated by the surrounding gate. -/
def coreCode (a b c p : Nat) : Nat :=
  wal c (wim (closureCode a b c p) (wn (requestCode b c p)))

/-- The actual native gate uses c as both matrix code and private label. -/
def gateCode (a b c : Nat) : Nat :=
  wn (wim (eqVac a b c) (wim (memVac a b c) (coreCode a b c c)))

universe u
variable {V : Type u}

theorem sat_negCode (mem : V → V → Prop) (hirr : ∀ x, ¬ mem x x)
    (e : Nat → V) (p : Nat) :
    Sat mem e (decode (wn p)) ↔ ¬ Sat mem e (decode p) := by
  rw [wn, sat_decode_imp, decode_one]
  constructor
  · intro h hp
    exact hirr (e 0) (h hp)
  · intro h hp
    exact False.elim (h hp)

theorem sat_subCode (mem : V → V → Prop) (e : Nat → V) (a b c : Nat) :
    Sat mem e (decode (subCode a b c)) ↔ Sat mem e (SafeSeed.subFormula a b c) := by
  simp only [subCode, SafeSeed.subFormula, decode_all, sat_decode_imp, decode_mem, Sat]

theorem sat_requestCode (mem : V → V → Prop) (e : Nat → V) (b c p : Nat) :
    Sat mem e (decode (requestCode b c p)) ↔
      Sat mem e (SafeSeed.requestFormula b c (decode p)) := by
  simp only [requestCode, SafeSeed.requestFormula, decode_all, sat_decode_imp, decode_mem, Sat]

theorem sat_responseCode (mem : V → V → Prop) (e : Nat → V) (a b c p : Nat) :
    Sat mem e (decode (responseCode a b c p)) ↔
      Sat mem e (SafeSeed.responseFormula a b c (decode p)) := by
  simp only [responseCode, SafeSeed.responseFormula, decode_all, Sat,
    sat_decode_imp, sat_subCode, sat_requestCode]

theorem sat_closureCode (mem : V → V → Prop) (hirr : ∀ x, ¬ mem x x)
    (e : Nat → V) (a b c p : Nat) :
    Sat mem e (decode (closureCode a b c p)) ↔
      Sat mem e (SafeSeed.closureFormula a b c (decode p)) := by
  simp only [closureCode, SafeSeed.closureFormula, decode_all, Sat,
    sat_decode_imp, decode_mem, sat_negCode mem hirr, NF.neg, sat_responseCode]

/-- The arithmetic core keeps exactly the same private binder as the named seed. -/
theorem sat_negativeCore (mem : V → V → Prop) (hirr : ∀ x, ¬ mem x x)
    (e : Nat → V) (a b c p : Nat) :
    Sat mem e (decode (wn (coreCode a b c p))) ↔
      Sat mem e (SafeSeed.seedFormula a b c (decode p)) := by
  simp only [coreCode, SafeSeed.seedFormula, sat_negCode mem hirr, decode_all,
    Sat, sat_decode_imp, NF.neg, sat_closureCode mem hirr, sat_requestCode]
  rfl

theorem sat_eqVac (mem : V → V → Prop) (e : Nat → V) (a b c : Nat)
    (hca : c ≠ a) (hcb : c ≠ b) : Sat mem e (decode (eqVac a b c)) := by
  rw [eqVac, sat_decode_imp, decode_eq, decode_all, decode_eq]
  intro h x
  simpa [Sat, update, Ne.symm hca, Ne.symm hcb] using h

theorem sat_memVac (mem : V → V → Prop) (e : Nat → V) (a b c : Nat)
    (hca : c ≠ a) (hcb : c ≠ b) : Sat mem e (decode (memVac a b c)) := by
  rw [memVac, sat_decode_imp, decode_mem, decode_all, decode_mem]
  intro h x
  simpa [Sat, update, Ne.symm hca, Ne.symm hcb] using h

/-- The complete native gate is equivalent to its seed under its exact guards. -/
theorem sat_gate_iff_seed (mem : V → V → Prop) (hirr : ∀ x, ¬ mem x x)
    (e : Nat → V) (a b c : Nat) (hca : c ≠ a) (hcb : c ≠ b) :
    Sat mem e (decode (gateCode a b c)) ↔
      Sat mem e (SafeSeed.seedFormula a b c (decode c)) := by
  have hs : Sat mem e (SafeSeed.seedFormula a b c (decode c)) ↔
      ¬ Sat mem e (decode (coreCode a b c c)) :=
    (sat_negativeCore mem hirr e a b c c).symm.trans
      (sat_negCode mem hirr e (coreCode a b c c))
  rw [gateCode, sat_negCode mem hirr, sat_decode_imp, sat_decode_imp]
  constructor
  · intro h
    apply hs.mpr
    intro hc
    exact h (fun _ _ => hc)
  · intro h hg
    exact (hs.mp h) (hg (sat_eqVac mem e a b c hca hcb) (sat_memVac mem e a b c hca hcb))

/-- Distinct roles give exactly the positive seed condition for the complement matrix. -/
theorem sat_gate_distinct_iff (mem : V → V → Prop) (hirr : ∀ x, ¬ mem x x)
    (e : Nat → V) (a b c : Nat) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    Sat mem e (decode (gateCode a b c)) ↔
      SeedProp mem (fun x y => ¬ Sat mem (update (update e a x) b y) (decode c)) (e a) :=
  (sat_gate_iff_seed mem hirr e a b c hca hcb).trans
    (SafeSeed.sat_seed_iff mem (decode c) c (decode_self_independent mem c)
      e a b hab hca hcb)

/-- For coincident roles the native numerical gate needs only empty sets and singletons. -/
theorem sat_gate_repeated (mem : V → V → Prop) (hirr : ∀ x, ¬ mem x x)
    (e : Nat → V) (r c : Nat) (hcr : c ≠ r)
    (hempty : ∃ C : V, ∀ y, ¬ mem y C)
    (hsingleton : ∀ z : V, ∃ C : V, ∀ y, mem y C ↔ y = z) :
    Sat mem e (decode (gateCode r r c)) :=
  (sat_gate_iff_seed mem hirr e r r c hcr hcr).mpr
    (SafeSeed.sat_seed_repeated mem (decode c) c (decode_self_independent mem c)
      e r hcr hempty hsingleton)

end K214.Numeric
