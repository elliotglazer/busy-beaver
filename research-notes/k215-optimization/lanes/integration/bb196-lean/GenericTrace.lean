module
public import GenericStep
public import PA196.Arithmetic.Machine.Exact.EndpointTraceAdequacy
@[expose] public section

/-! Generic exact-length trace adequacy, parameterized from the pinned PA196
proof. Provisional helper pending focused compilation; not a frozen endpoint. -/
namespace BusyBeaver196.Standard
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PA196.Arithmetic.Machine.Exact
open PA.NatTape PA.StepFormula
open PA.HaltingFormula (encodePrefix nth_encodePrefix decodeControl controlCode_decode)

def run (m : Machine) : Nat → PA.NatTape.Configuration → Option PA.NatTape.Configuration
  | 0, c => some c
  | n+1, c => (step m c).bind (run m n)

def haltsAt (m : Machine) (n : Nat) : Prop :=
  ∃ d, run m n PA.NatTape.blank = some d ∧ d.control = halt

def encodedTrace (m : Machine) (n qs ls rs : Nat) : Prop :=
  nth qs 0 = 0 ∧ nth ls 0 = 0 ∧ nth rs 0 = 0 ∧ nth qs n = 196 ∧
    ∀ i < n, relation m (nth qs i) (nth ls i) (nth rs i)
      (nth qs (i+1)) (nth ls (i+1)) (nth rs (i+1))

theorem traceFormula_correct (m : Machine) (n : Nat) :
    (Nat ⊧/![n] (traceFormula m)) ↔ ∃ qs ls rs, encodedTrace m n qs ls rs := by
  have hf (b : Fin 6 → Nat) : (Nat ⊧/b (stepFormula m)) ↔
      relation m (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) := by
    have hb : b = ![b 0,b 1,b 2,b 3,b 4,b 5] := by
      simp [funext_iff,Fin.forall_fin_succ]
    conv_lhs => rw [hb]
    exact formula_correct m _ _ _ _ _ _
  simp [traceFormula,nth_defined.df,encodedTrace,hf,eq_comm]

def path (m : Machine) (n : Nat) (c d : PA.NatTape.Configuration) : Prop :=
  ∃ f : Nat → PA.NatTape.Configuration, f 0 = c ∧ f n = d ∧
    ∀ i < n, step m (f i) = some (f (i + 1))

theorem run_iff_path (m : Machine) (n : Nat) (c d : PA.NatTape.Configuration) :
    run m n c = some d ↔ path m n c d := by
  induction n generalizing c d with
  | zero =>
    simp only [run, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨fun _ => c,rfl,rfl,by omega⟩
    · rintro ⟨f,hc,hd,_⟩
      exact hc.symm.trans hd
  | succ n ih =>
    constructor
    · intro h
      cases hs : step m c with
      | none => simp [run,hs] at h
      | some c1 =>
        simp only [run,hs,Option.bind_some] at h
        rcases (ih c1 d).mp h with ⟨f,hf0,hfn,hf⟩
        refine ⟨fun i => Nat.casesOn i c f,rfl,hfn,?_⟩
        intro i hi
        cases i with
        | zero =>
          change step m c = some (f 0)
          simpa only [hf0] using hs
        | succ i => exact hf i (by omega)
    · rintro ⟨f,hf0,hfn,hf⟩
      have hs : step m c = some (f 1) := by simpa only [hf0] using hf 0 (by omega)
      have ht : run m n (f 1) = some d := (ih _ _).mpr
        ⟨fun i => f (i+1),rfl,hfn,fun i hi => hf (i+1) (by omega)⟩
      simp [run,hs,ht]

theorem haltsAt_encodedTrace (m : Machine) (n : Nat) (h : haltsAt m n) :
    ∃ qs ls rs, encodedTrace m n qs ls rs := by
  rcases h with ⟨d,hr,hd⟩
  rcases (run_iff_path m n _ d).mp hr with ⟨f,hf0,hfn,hf⟩
  let qs := encodePrefix (n+1) (fun i => controlCode (f i).control)
  let ls := encodePrefix (n+1) (fun i => (f i).left)
  let rs := encodePrefix (n+1) (fun i => (f i).right)
  have hq i (hi : i ≤ n) : nth qs i = controlCode (f i).control :=
    nth_encodePrefix _ _ _ (by omega)
  have hl i (hi : i ≤ n) : nth ls i = (f i).left :=
    nth_encodePrefix _ _ _ (by omega)
  have hb i (hi : i ≤ n) : nth rs i = (f i).right :=
    nth_encodePrefix _ _ _ (by omega)
  refine ⟨qs,ls,rs,?_,?_,?_,?_,?_⟩
  · rw [hq 0 (by omega),hf0]; rfl
  · rw [hl 0 (by omega),hf0]; rfl
  · rw [hb 0 (by omega),hf0]; rfl
  · rw [hq n (by omega),hfn,hd]; rfl
  · intro i hi
    rw [hq i (by omega),hl i (by omega),hb i (by omega),
      hq (i+1) (by omega),hl (i+1) (by omega),hb (i+1) (by omega)]
    exact (relation_iff_step m _ _).mpr (hf i hi)

theorem relation_source_bound (m : Machine) {q l r q' l' r' : Nat}
    (h : relation m q l r q' l' r') : q < 196 := by
  rcases h with ⟨src,read,hq,_,_⟩
  rw [hq]
  exact src.isLt

theorem encodedTrace_haltsAt (m : Machine) {n qs ls rs : Nat} (h : encodedTrace m n qs ls rs) :
    haltsAt m n := by
  rcases h with ⟨hq0,hl0,hr0,hqn,hsteps⟩
  let f : Nat → PA.NatTape.Configuration := fun i =>
    ⟨decodeControl (nth qs i),nth ls i,nth rs i⟩
  have hb i (hi : i ≤ n) : nth qs i ≤ 196 := by
    by_cases hin : i < n
    · exact Nat.le_of_lt (relation_source_bound m (hsteps i hin))
    · have : i = n := by omega
      simp [this,hqn]
  have hcodes i (hi : i ≤ n) : controlCode (f i).control = nth qs i :=
    controlCode_decode (hb i hi)
  have hf0 : f 0 = PA.NatTape.blank := by
    simp only [f,hq0,hl0,hr0]
    rfl
  have hfn : (f n).control = halt := by
    simp [f,hqn,decodeControl,halt]
  refine ⟨f n,(run_iff_path m n _ _).mpr ⟨f,hf0,rfl,?_⟩,hfn⟩
  intro i hi
  apply (relation_iff_step m _ _).mp
  rw [hcodes i (by omega),hcodes (i+1) (by omega)]
  exact hsteps i hi

theorem traceFormula_iff_haltsAt (m : Machine) (n : Nat) :
    (Nat ⊧/![n] (traceFormula m)) ↔ haltsAt m n := by
  rw [traceFormula_correct]
  exact ⟨fun ⟨_,_,_,h⟩ => encodedTrace_haltsAt m h, haltsAt_encodedTrace m n⟩

end BusyBeaver196.Standard
