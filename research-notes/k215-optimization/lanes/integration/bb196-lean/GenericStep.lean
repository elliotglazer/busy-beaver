module
public import DefinitionsProposal
@[expose] public section

/-! Generic standard-model step adequacy for the proposed all-machine BB
formulas. Adapted from the pinned PA196 PAStepFormula/PAStepSemantics files.
Untracked helper pending compilation and source-facing declaration approval.
No endpoint, axiom, or admitted proof is declared here. -/
namespace BusyBeaver196.Standard
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PA196.Arithmetic.Machine.Exact
open PA.NatTape PA.StepFormula

/-- The two-stack step for an arbitrary table of the stated BB carrier. -/
def step (m : Machine) (c : PA.NatTape.Configuration) : Option PA.NatTape.Configuration :=
  c.control.map fun q => advance (m q (c.right.testBit 0)) c

def rowRelation (m : Machine) (src : WorkingState) (read : Bool)
    (q l r q' l' r' : Nat) : Prop :=
  let a := m src read
  q = src.val ∧ q' = controlCode a.next ∧
    if a.right then
      ∃ t, r = 2 * t + read.toNat ∧ l' = 2 * l + a.write.toNat ∧ r' = t
    else
      ∃ t u e, (e = 0 ∨ e = 1) ∧ l = 2 * u + e ∧
        r = 2 * t + read.toNat ∧ l' = u ∧ r' = 2 * (2 * t + a.write.toNat) + e

theorem rowFormula_correct (m : Machine) (src : WorkingState) (read : Bool)
    (q l r q' l' r' : Nat) :
    (Nat ⊧/![q,l,r,q',l',r'] (BusyBeaver196.rowFormula m src read)) ↔
      rowRelation m src read q l r q' l' r' := by
  cases hd : (m src read).right <;> simp [BusyBeaver196.rowFormula, rowRelation, hd]; aesop

def relation (m : Machine) (q l r q' l' r' : Nat) : Prop :=
  ∃ src read, rowRelation m src read q l r q' l' r'

theorem disjoin_correct (m : Machine) (rs : List (WorkingState × Bool))
    (q l r q' l' r' : Nat) :
    (Nat ⊧/![q,l,r,q',l',r'] (BusyBeaver196.disjoin m rs)) ↔
      ∃ p ∈ rs, rowRelation m p.1 p.2 q l r q' l' r' := by
  induction rs with
  | nil => simp [BusyBeaver196.disjoin]
  | cons p rs ih =>
    rcases p with ⟨src, read⟩
    simp [BusyBeaver196.disjoin, rowFormula_correct, ih]

theorem formula_correct (m : Machine) (q l r q' l' r' : Nat) :
    (Nat ⊧/![q,l,r,q',l',r'] (stepFormula m)) ↔ relation m q l r q' l' r' := by
  rw [stepFormula, disjoin_correct]
  simp [relation, PA.StepFormula.rows]

theorem rowRelation_step (m : Machine) (src : WorkingState) (read : Bool)
    (c c' : PA.NatTape.Configuration)
    (h : rowRelation m src read (controlCode c.control) c.left c.right
      (controlCode c'.control) c'.left c'.right) :
    step m c = some c' := by
  rcases c with ⟨q,l,r⟩
  rcases c' with ⟨q',l',r'⟩
  dsimp [rowRelation] at h
  rcases h with ⟨hq,hq',h⟩
  have hq0 : q = some src := controlCode_injective hq
  have hq1 : q' = (m src read).next := controlCode_injective hq'
  subst q
  subst q'
  cases hd : (m src read).right
  · simp only [hd, Bool.false_eq_true, ite_false] at h
    rcases h with ⟨t,u,e,he,hl,hr,hl',hr'⟩
    subst r
    subst l'
    subst r'
    have hrb : (2 * t + read.toNat).testBit 0 = read := push_head read t
    have hrd : (2 * t + read.toNat) / 2 = t := push_div read t
    simp only [step, hrb, Option.map_some, advance, hd,
      Bool.false_eq_true, ite_false, hrd]
    rcases he with he | he <;> subst e <;> subst l
    · simp [push, Nat.testBit_zero, Nat.mul_comm]
    · simp [push, Nat.testBit_zero, Nat.mul_comm]; omega
  · simp only [hd, ite_true] at h
    rcases h with ⟨t,hr,hl,hr'⟩
    subst r
    subst l'
    subst r'
    have hrb : (2 * t + read.toNat).testBit 0 = read := push_head read t
    have hrd : (2 * t + read.toNat) / 2 = t := push_div read t
    simp [step,hrb,advance,hd,push,hrd]

theorem step_rowRelation (m : Machine) (c c' : PA.NatTape.Configuration)
    (h : step m c = some c') :
    relation m (controlCode c.control) c.left c.right
      (controlCode c'.control) c'.left c'.right := by
  cases hq : c.control with
  | none => simp [step,hq] at h
  | some src =>
    simp only [step,hq,Option.map_some,Option.some.injEq] at h
    subst c'
    refine ⟨src,c.right.testBit 0,?_,?_,?_⟩
    · rfl
    · cases hd : (m src (c.right.testBit 0)).right <;>
        simp only [advance,hd,Bool.false_eq_true,ite_false,ite_true]
    · cases hd : (m src (c.right.testBit 0)).right
      · simp only [hd,Bool.false_eq_true,ite_false,advance]
        refine ⟨c.right / 2,c.left / 2,(c.left.testBit 0).toNat,?_,
          nat_split c.left,nat_split c.right,rfl,rfl⟩
        cases c.left.testBit 0 <;> simp
      · simp only [hd,ite_true,advance]
        exact ⟨c.right / 2,nat_split c.right,rfl,rfl⟩

theorem relation_iff_step (m : Machine) (c c' : PA.NatTape.Configuration) :
    relation m (controlCode c.control) c.left c.right
      (controlCode c'.control) c'.left c'.right ↔ step m c = some c' := by
  constructor
  · rintro ⟨src,read,h⟩
    exact rowRelation_step m src read c c' h
  · exact step_rowRelation m c c'

/-- Row arithmetic exactly describes the two-stack transition for every table. -/
theorem formula_iff_step (m : Machine) (c c' : PA.NatTape.Configuration) :
    (Nat ⊧/![controlCode c.control,c.left,c.right,
      controlCode c'.control,c'.left,c'.right] (stepFormula m)) ↔
        step m c = some c' :=
  (formula_correct m _ _ _ _ _ _).trans (relation_iff_step m c c')

end BusyBeaver196.Standard
