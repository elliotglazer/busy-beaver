module
public import PA196.Arithmetic.Machine.Exact.PAStepSemantics
@[expose] public section

/-! Standard-input reflection for the exact PA196 arithmetic row formula.
Draft helper implementation: no endpoint is frozen and no compilation claim
is made until the focused checker succeeds. -/
namespace BusyBeaver196.LiteralFinite
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PA196.Arithmetic.Machine.Exact
open PA.NatTape PA.StepFormula

section Models
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* PA.theory]

lemma standard_of_le_nat (n : Nat) (x : V) (h : x ≤ (n : V)) :
    ∃ m : Nat, x = (m : V) := by
  have hb : x < ORingStructure.numeral (n+1) := by
    simpa only [numeral_eq_natCast, Nat.cast_add, Nat.cast_one] using
      (lt_of_le_of_lt h (lt_add_one (n : V)))
  obtain ⟨m,_,hm⟩ := iff_lt_numeral_exists_numeral.mp hb
  exact ⟨m, by simpa only [numeral_eq_natCast] using hm⟩

def modelRow (src : WorkingState) (read : Bool)
    (q l r q' l' r' : V) : Prop :=
  let a := row src read
  q = (src.val : V) ∧ q' = (controlCode a.next : V) ∧
    if a.right then
      ∃ t, r = 2*t + (read.toNat : V) ∧
        l' = 2*l + (a.write.toNat : V) ∧ r' = t
    else
      ∃ t u e, (e=0 ∨ e=1) ∧ l=2*u+e ∧
        r=2*t+(read.toNat : V) ∧ l'=u ∧
        r'=2*(2*t+(a.write.toNat : V))+e

lemma rowFormula_model (src : WorkingState) (read : Bool)
    (q l r q' l' r' : V) :
    (V ⊧/![q,l,r,q',l',r'] (PA.StepFormula.rowFormula src read)) ↔
      modelRow src read q l r q' l' r' := by
  cases hd : (row src read).right <;>
    simp [PA.StepFormula.rowFormula, modelRow, hd, numeral_eq_natCast,
      one_add_one_eq_two] <;> aesop

lemma disjoin_model (rs : List (WorkingState × Bool))
    (q l r q' l' r' : V) :
    (V ⊧/![q,l,r,q',l',r'] (PA.StepFormula.disjoin rs)) ↔
      ∃ p ∈ rs, modelRow p.1 p.2 q l r q' l' r' := by
  induction rs with
  | nil => simp [PA.StepFormula.disjoin]
  | cons p rs ih =>
    rcases p with ⟨src,read⟩
    simp [PA.StepFormula.disjoin, rowFormula_model, ih]

lemma row_reflects_standard_input (src : WorkingState) (read : Bool)
    (c : PA.NatTape.Configuration) (q' l' r' : V)
    (h : modelRow src read (controlCode c.control : V)
      (c.left : V) (c.right : V) q' l' r') :
    ∃ d : PA.NatTape.Configuration, PA.NatTape.step c = some d ∧
      q'=(controlCode d.control : V) ∧ l'=(d.left : V) ∧ r'=(d.right : V) := by
  rcases h with ⟨hq,hq',h⟩
  have hqN : controlCode c.control=src.val := by exact_mod_cast hq
  cases hd : (row src read).right
  · simp only [hd, Bool.false_eq_true, ite_false] at h
    rcases h with ⟨t,u,e,he,hl,hr,hl',hr'⟩
    have ht : t ≤ (c.right : V) := by
      rw [hr]
      exact le_trans le_two_mul_left (by simp)
    have hu : u ≤ (c.left : V) := by
      rw [hl]
      exact le_trans le_two_mul_left (by simp)
    obtain ⟨tN,rfl⟩ := standard_of_le_nat c.right t ht
    obtain ⟨uN,rfl⟩ := standard_of_le_nat c.left u hu
    have hrN : c.right=2*tN+read.toNat := by exact_mod_cast hr
    rcases he with he | he <;> subst e
    · have hlN : c.left=2*uN+0 := by exact_mod_cast hl
      let d : PA.NatTape.Configuration :=
        ⟨(row src read).next,uN,2*(2*tN+(row src read).write.toNat)+0⟩
      refine ⟨d,rowRelation_step src read c d ?_,hq',hl',?_⟩
      · refine ⟨hqN,rfl,?_⟩
        simp only [hd,Bool.false_eq_true,ite_false]
        exact ⟨tN,uN,0,Or.inl rfl,hlN,hrN,rfl,rfl⟩
      · simpa [d] using hr'
    · have hlN : c.left=2*uN+1 := by exact_mod_cast hl
      let d : PA.NatTape.Configuration :=
        ⟨(row src read).next,uN,2*(2*tN+(row src read).write.toNat)+1⟩
      refine ⟨d,rowRelation_step src read c d ?_,hq',hl',?_⟩
      · refine ⟨hqN,rfl,?_⟩
        simp only [hd,Bool.false_eq_true,ite_false]
        exact ⟨tN,uN,1,Or.inr rfl,hlN,hrN,rfl,rfl⟩
      · simpa [d] using hr'
  · simp only [hd,ite_true] at h
    rcases h with ⟨t,hr,hl',hr'⟩
    have ht : t ≤ (c.right : V) := by
      rw [hr]
      exact le_trans le_two_mul_left (by simp)
    obtain ⟨tN,rfl⟩ := standard_of_le_nat c.right t ht
    have hrN : c.right=2*tN+read.toNat := by exact_mod_cast hr
    let d : PA.NatTape.Configuration :=
      ⟨(row src read).next,2*c.left+(row src read).write.toNat,tN⟩
    refine ⟨d,rowRelation_step src read c d ?_,hq',?_,hr'⟩
    · refine ⟨hqN,rfl,?_⟩
      simp only [hd,ite_true]
      exact ⟨tN,hrN,rfl,rfl⟩
    · simpa [d] using hl'

/-- Even if the output variables live in a nonstandard PA model, a row from
a standard configuration has exactly the standard finite successor. -/
lemma step_reflects_standard_input (c : PA.NatTape.Configuration) (q' l' r' : V)
    (h : V ⊧/![(controlCode c.control : V),(c.left : V),(c.right : V),q',l',r']
      PA.StepFormula.formula) :
    ∃ d : PA.NatTape.Configuration, PA.NatTape.step c = some d ∧
      q'=(controlCode d.control : V) ∧ l'=(d.left : V) ∧ r'=(d.right : V) := by
  obtain ⟨⟨src,read⟩,_,hr⟩ := (disjoin_model (V:=V) PA.StepFormula.rows
    (controlCode c.control : V) (c.left : V) (c.right : V) q' l' r').mp h
  exact row_reflects_standard_input src read c q' l' r' hr

end Models
#print axioms step_reflects_standard_input
end BusyBeaver196.LiteralFinite


