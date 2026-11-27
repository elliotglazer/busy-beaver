module
public import LiteralStandardStep
public import PA196.Arithmetic.Machine.Exact.PAHaltingFormula
@[expose] public section

/-! Draft finite-index trace extraction. This uses external induction only;
it does not assert uniform internal PA nonhalting. Awaiting focused compile. -/
namespace BusyBeaver196.LiteralFinite
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PA196.Arithmetic.Machine.Exact
open PA.NatTape PA.StepFormula

lemma run_succ_last (n : Nat) (c : PA.NatTape.Configuration) :
    PA.NatTape.run (n+1) c = (PA.NatTape.run n c).bind PA.NatTape.step := by
  induction n generalizing c with
  | zero => simp [PA.NatTape.run]
  | succ n ih =>
    cases hs : PA.NatTape.step c with
    | none => simp [PA.NatTape.run,hs]
    | some d => simpa only [PA.NatTape.run,hs,Option.bind_some] using ih d

section Models
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* PA.theory]

def modelTrace (n qs ls rs : V) : Prop :=
  nth qs 0=0 ∧ nth ls 0=0 ∧ nth rs 0=0 ∧ nth qs n=196 ∧
    ∀ i<n, V ⊧/![nth qs i,nth ls i,nth rs i,
      nth qs (i+1),nth ls (i+1),nth rs (i+1)] PA.StepFormula.formula

/-- A trace of standard length in any PA model determines a genuine finite
run, even when its three sequence codes are nonstandard. -/
lemma finite_trace_halts (n : Nat) (qs ls rs : V)
    (h : modelTrace (n : V) qs ls rs) : PA.NatTape.Halts PA.NatTape.blank := by
  rcases h with ⟨hq0,hl0,hr0,hqn,hsteps⟩
  have run_prefix : ∀ i : Nat, i≤n →
      ∃ c : PA.NatTape.Configuration,
        PA.NatTape.run i PA.NatTape.blank=some c ∧
        nth qs (i : V)=(controlCode c.control : V) ∧
        nth ls (i : V)=(c.left : V) ∧ nth rs (i : V)=(c.right : V) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨PA.NatTape.blank,rfl,?_,?_,?_⟩
      · simpa [PA.NatTape.blank,controlCode,start,target] using hq0
      · simpa [PA.NatTape.blank] using hl0
      · simpa [PA.NatTape.blank] using hr0
    | succ i ih =>
      intro hi
      obtain ⟨c,hc,hq,hl,hr⟩ := ih (by omega)
      have hiV : (i : V)<(n : V) := by exact_mod_cast (show i<n from by omega)
      have hs := hsteps (i : V) hiV
      rw [hq,hl,hr] at hs
      obtain ⟨d,hd,hq',hl',hr'⟩ := step_reflects_standard_input c _ _ _ hs
      refine ⟨d,?_,?_,?_,?_⟩
      · rw [run_succ_last,hc]
        exact hd
      · simpa only [Nat.cast_add,Nat.cast_one] using hq'
      · simpa only [Nat.cast_add,Nat.cast_one] using hl'
      · simpa only [Nat.cast_add,Nat.cast_one] using hr'
  obtain ⟨c,hc,hq,_,_⟩ := run_prefix n le_rfl
  have hcode : controlCode c.control=196 := by exact_mod_cast (hq.symm.trans hqn)
  have hh : c.control=halt := controlCode_injective hcode
  exact ⟨n,c,hc,hh⟩

end Models
#print axioms finite_trace_halts
end BusyBeaver196.LiteralFinite



