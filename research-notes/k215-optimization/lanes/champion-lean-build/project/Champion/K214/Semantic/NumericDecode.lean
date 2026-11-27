module
public import Champion.K214.Semantic.SafeSeedRepeated
public import PA196.Logic.Decode

/-!
The exact PA-backend numerical decoder interpreted as K214 membership.
Source: pa196-calibration.txt, sections 1 and 5. Only the pinned PA196
syntax, arithmetic and decoder are reused. No PA proof-calculus soundness
or pointed-separation theorem is used. Truth remains distinct from falsity.
-/

@[expose] public section
namespace K214.Numeric

open SetTheory.BusyBeaver.ZFC.Tarski

/-- Translate container-first membership into the member-first named syntax. -/
def toFormula : PA196.Logic.Named → NF
  | .truth => SetTheory.BusyBeaver.ZFC.Code254.T0
  | .imp p q => .imp (toFormula p) (toFormula q)
  | .mem container member => .rel member container
  | .eq a b => .eq a b
  | .all a p => .all a (toFormula p)

/-- The existing total body-first numerical decoder with the K interpretation. -/
def decode (n : Nat) : NF := toFormula (PA196.Logic.NumericDecode.decode n)

universe u
variable {V : Type u}

/-- The only change of interpretation is reversal of the membership arguments. -/
theorem sat_toFormula (mem : V → V → Prop) (p : PA196.Logic.Named) (e : Nat → V) :
    Sat mem e (toFormula p) ↔ p.eval (fun container member => mem member container) e := by
  induction p generalizing e with
  | truth =>
    constructor
    · intro _
      trivial
    · intro _ h
      exact h
  | mem container member => exact Iff.rfl
  | eq a b => exact Iff.rfl
  | imp p q ihp ihq =>
    simp only [toFormula, Sat, PA196.Logic.Named.eval, ihp, ihq]
  | all a p ih =>
    change (∀ x, Sat mem (update e a x) (toFormula p)) ↔
      ∀ x, p.eval (fun container member => mem member container) (update e a x)
    apply forall_congr'
    intro x
    exact ih (update e a x)

/-- Evaluation correspondence for every raw natural code, including zero. -/
theorem sat_decode (mem : V → V → Prop) (n : Nat) (e : Nat → V) :
    Sat mem e (decode n) ↔ (PA196.Logic.NumericDecode.decode n).eval
      (fun container member => mem member container) e :=
  sat_toFormula mem (PA196.Logic.NumericDecode.decode n) e

theorem decode_zero : decode 0 = SetTheory.BusyBeaver.ZFC.Code254.T0 := rfl

theorem decode_one : decode 1 = NF.rel 0 0 := rfl

/-- The raw membership fields are container first. -/
theorem decode_mem (container member : Nat) :
    decode (PA196.Logic.wel container member) = NF.rel member container := by
  simp only [decode, PA196.Logic.NumericDecode.decode_mem, toFormula]

theorem decode_eq (a b : Nat) :
    decode (PA196.Logic.weq a b) = NF.eq a b := by
  simp only [decode, PA196.Logic.NumericDecode.decode_eq, toFormula]

/-- The quantifier label is the right numeric pairing component. -/
theorem decode_all (a p : Nat) :
    decode (PA196.Logic.wal a p) = NF.all a (decode p) := by
  simp only [decode, PA196.Logic.NumericDecode.decode_all, toFormula]

/-- A syntactic implication equation requires excluding the zero/zero collision. -/
theorem decode_imp (a b : Nat) (h : 0 < a + b) :
    decode (PA196.Logic.wim a b) = NF.imp (decode a) (decode b) := by
  simp only [decode, PA196.Logic.NumericDecode.decode_imp a b h, toFormula]

/-- Implication semantics is valid even in the zero/zero case. -/
theorem sat_decode_imp (mem : V → V → Prop) (e : Nat → V) (a b : Nat) :
    Sat mem e (decode (PA196.Logic.wim a b)) ↔
      (Sat mem e (decode a) → Sat mem e (decode b)) := by
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    change Sat mem e SetTheory.BusyBeaver.ZFC.Code254.T0 ↔
      (Sat mem e SetTheory.BusyBeaver.ZFC.Code254.T0 →
        Sat mem e SetTheory.BusyBeaver.ZFC.Code254.T0)
    exact ⟨fun _ h => h, fun _ h => h⟩
  · rw [decode_imp a b (by omega)]
    exact Iff.rfl

/-- Exact semantic independence from the code's own variable name. -/
theorem decode_self_independent (mem : V → V → Prop) (n : Nat)
    (e1 e2 : Nat → V) (h : ∀ v, v ≠ n → e1 v = e2 v) :
    Sat mem e1 (decode n) ↔ Sat mem e2 (decode n) := by
  rw [sat_decode, sat_decode]
  apply PA196.Logic.Named.eval_agree
  intro v hv
  apply h
  intro hvn
  subst v
  have hn := PA196.Logic.Named.free_in_names (PA196.Logic.NumericDecode.decode n) n hv
  rw [PA196.Logic.NumericDecode.self_fresh] at hn
  cases hn

end K214.Numeric
