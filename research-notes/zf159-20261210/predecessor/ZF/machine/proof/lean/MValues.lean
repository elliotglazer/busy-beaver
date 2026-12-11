import MCan
import OpenNightTr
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
open OpenNight
local notation "F" => cFA A
set_option maxRecDepth 4096

/-- A code valued in the canonical world. The test for provability
    stays a definable predicate even on nonstandard donor formulas. -/
def V (a : A) (w : World P) := w.has (val (tr a))
def Pr (mark : A) (P : A → Prop) (a : A) := P (I mark (val (tr a)))

include r

theorem defPr (mark : A) {k} {a : (Fin k → A) → A} (ha : PAFunN k a) :
    PADefN k (fun xs => Pr mark P (a xs)) :=
  r.defP (paFun_cIA (paFun_const mark) (defVal (defTr ha)))

theorem prIff (mark a : A) :
    Pr mark P a ↔ ∀ w : World P, w.has mark → V a w := by
  constructor
  · exact fun h w hm => w.mp (w.th h) hm
  · exact fun h => valid r (fun w => (imp r w _ _).mpr (h w))

theorem vi (a b : A) (w : World P) : V (I a b) w ↔ (V a w → V b w) := by
  unfold V
  rw [trI,valI,imp r]
theorem vq (i a : A) (w : World P) : V (Q i a) w ↔ ∀ v, rel (idx i) w v → V a v := by
  unfold V
  rw [trQ,valQ,box r]
theorem valBot (w : World P) : w.has (val F) ↔ False := by
  rw [valF]
  exact bot r w 0
theorem vf (w : World P) : V F w ↔ False := by
  rw [V,trF,valBot r]
theorem v1 (w : World P) : V 1 w ↔ False := by
  rw [V,tr1,valBot r]
theorem v0 (w : World P) : V 0 w := by
  rw [V,tr0,val0]
  exact w.th r.ax0

theorem vnot (p : A) (w : World P) : w.has (val (trNot p)) ↔ ¬w.has (val p) := by
  rw [trNot,valI,imp r,valBot r]
theorem vand (a b : A) (w : World P) :
    w.has (val (trAnd a b)) ↔ w.has (val a) ∧ w.has (val b) := by
  rw [trAnd,vnot r,valI,imp r,vnot r]
  tauto

theorem old16 (a d h : A) (w : World P) : V (cAxA16A A a d h) w := by
  simp only [cAxA16A,vi r,vq r,vf r]
  intro e n
  apply Classical.byContradiction
  intro k
  exact n (fun v t => e v t (fun z => k (z w (relSymm r t))))

theorem old7 (a d h u : A) (w : World P) : V (cAxA7A A a d h u) w := by
  simp only [cAxA7A,vi r]
  intro t s _
  apply Classical.byContradiction
  intro n
  exact n (s (t (fun a => False.elim (n a))))

#print axioms defPr
#print axioms prIff
#print axioms old16
#print axioms old7
end Mid
