import MWorld
noncomputable section
namespace Mid
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
open NightPA
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "I" => cIA A
local notation "Q" => cQA A
local notation "E" => cEA A
local notation "L" => cMA A
variable {P : PAM M → Prop} (r : Rules P)
set_option maxHeartbeats 1500000

include r
theorem a16 (w : World P) (a d h : A)
    (hh : w.has (Q d (I (I (Q d h) a) a))) (na : ¬w.has (Q d a)) : w.has h :=
  w.mp (w.mp (w.th (r.axA16 a d h)) hh) ((neg r w d _).mpr na)

theorem symm1 (d h : A) (w : World P) (bad : ¬w.has (Q d (negCode d (Q d h)))) : w.has h := by
  apply a16 r w (negCode d (Q d h)) d h _ bad
  apply w.th
  apply r.gen
  apply valid r
  intro z
  rw [imp r,imp r,neg r]
  exact fun r h => r h h

theorem monotone (d : A) {x y : A} (e : P (I x y)) (w : World P)
    (hx : w.has (Q d x)) : w.has (Q d y) := by
  apply Classical.byContradiction
  intro n
  apply (neg r w d (Q d x)).mp _ hx
  apply a16 r w y d (negCode d (Q d x)) _ n
  apply w.th
  apply r.gen
  apply valid r
  intro z
  rw [imp r,imp r]
  intro a
  by_cases k : z.has (Q d (negCode d (Q d x)))
  · exact a k
  · exact z.mp (z.th e) (symm1 r d x z k)

theorem liftMP (d : A) {x y : A} (w : World P)
    (f : w.has (Q d (I x y))) (hx : w.has (Q d x)) : w.has (Q d y) := by
  apply Classical.byContradiction
  intro n
  apply (neg r w d (Q d x)).mp _ hx
  apply a16 r w y d (negCode d (Q d x)) _ n
  apply monotone r d _ w f
  apply valid r
  intro z
  rw [imp r,imp r,imp r,imp r]
  intro e a
  by_cases k : z.has (Q d (negCode d (Q d x)))
  · exact a k
  · exact e (symm1 r d x z k)

def rel (d : A) (w z : World P) := ∀ p, w.has (Q d p) → z.has p

theorem relSymm {d : A} {w z : World P} (hr : rel d w z) : rel d z w := by
  intro p h
  apply symm1 r d p w
  intro n
  exact (neg r z d _).mp (hr _ n) h

theorem box (d p : A) (w : World P) : w.has (Q d p) ↔ ∀ v, rel d w v → v.has p := by
  refine ⟨fun h v r => r p h,?_⟩
  intro h
  let c : Set A := fun n => w.has (Q d n)
  have k : Ded P c p := by
    apply Classical.byContradiction
    intro n
    obtain ⟨z,hz,b⟩ := falsify r n
    exact b (h z hz)
  clear h
  induction k with
  | ax h => exact w.th (r.gen d h)
  | loc h => exact h
  | mp _ _ f a => exact liftMP r d w f a


def dia (d p : A) := negCode 0 (Q d (negCode 0 p))
def both (p q : A) := negCode 0 (I p (negCode 0 q))
def equiv (p q : A) := both (I p q) (I q p)
theorem diaEval (w : World P) (i p : A) :
    w.has (dia i p) ↔ ∃ v, rel i w v ∧ v.has p := by
  simp only [dia,neg r,box r]
  push Not
  rfl

theorem bothEval (w : World P) (p q : A) :
    w.has (both p q) ↔ w.has p ∧ w.has q := by
  rw [both,neg r,imp r,neg r]; tauto

theorem equivEval (w : World P) (p q : A) :
    w.has (equiv p q) ↔ (w.has p ↔ w.has q) := by
  rw [equiv,bothEval r,imp r,imp r]; tauto

theorem rich (p n : A) : ∃ z, n < z ∧ ∀ w : World P, w.has z ↔ w.has p := by
  refine ⟨I (I n n) p,lt_trans (left_lt_cIP n n) (left_lt_cIP _ _),fun w => ?_⟩
  rw [imp r,imp r]
  exact ⟨fun h => h id,fun h _ => h⟩

#print axioms relSymm
#print axioms box
#print axioms rich
end Mid
