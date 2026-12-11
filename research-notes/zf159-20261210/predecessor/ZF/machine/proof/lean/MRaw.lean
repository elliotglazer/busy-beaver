import MCan
import OpenNightSafe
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
set_option maxHeartbeats 220000
open OpenNight

/-- This extension gives a true positive diagonal. It is never used as
an ordinary membership atom by the pure translation. -/
def inc (x y : A) (w : World P) := ¬w.has (L x y)
def cp (x y : A) (w : World P) := ¬w.has (E x y)
def off (i : A) (w : World P) := ¬w.has i

def B (x c : A) (p : World P → Prop) (w : World P) :=
  ∀ t, rel x w t → p t → ∃ u, rel x t u ∧ p u ∧ inc x c u
def U (x y c : A) (w : World P) :=
  ∀ t, rel c w t → inc c y t → inc c x t
def H (x y c : A) (p : World P → Prop) (w : World P) :=
  ∀ t, rel x w t → inc x c t → ∃ u, rel y t u ∧ p u ∧
      ∀ s, rel y u s → U x y c s → B x c p s

theorem incL (w : World P) (x y : A) : w.has (L x y) ↔ ¬inc x y w := by
  unfold inc; tauto
include r
theorem raw {c x y : A} (cx : c ≠ x) (cy : c ≠ y) (w : World P) :
    w.has (J168.cVMQA A c x y) ∧ w.has (J168.cA34QA A c x y) ∧
      ¬w.has (J168.cCoreQA A c x y) := by
  have h : w.has (I (I (J168.cA34QA A c x y)
      (I (J168.cVMQA A c x y) (J168.cCoreQA A c x y))) (botCode x)) :=
    w.th (r.axG c x y cx cy)
  rw [imp r,bot r,imp r,imp r] at h
  exact ⟨Classical.byContradiction (fun n => h (fun _ a => (n a).elim)),
    Classical.byContradiction (fun n => h (fun a _ => (n a).elim)),fun e => h (fun _ _ => e)⟩

theorem readB (w : World P) (c x : A) :
    w.has (J168.cHBA A c x) ↔ B x c (off c) w := by
  change w.has (Q x (I (Q x (I (I (L x c) c) c)) c)) ↔ _
  simp only [box r,imp r,incL,B,off]
  constructor
  · intro h u e n
    apply Classical.byContradiction
    intro k
    apply n
    apply h u e
    intro v s p
    apply Classical.byContradiction
    intro g
    exact g (p (fun m => False.elim (k ⟨v,s,g,m⟩)))
  · intro h u e g
    apply Classical.byContradiction
    intro n
    obtain ⟨v,s,t,m⟩ := h u e n
    exact t (g v s (fun nm => False.elim (nm m)))

theorem readH (w : World P) (c x y : A) :
    w.has (J168.cHPA A c x y) ↔ H x y c (off c) w := by
  change w.has (Q x (I (Q y (I (Q y (I (Q c (I (L c x) (L c y)))
    (J168.cHBA A c x))) c)) (L x c))) ↔ _
  simp only [box r,imp r,incL,readB r,H,U,off]
  constructor
  · intro h u e m
    apply Classical.byContradiction
    intro k
    apply h u e _ m
    intro v s g
    apply Classical.byContradiction
    intro nv
    exact k ⟨v,s,nv,fun t rt j => g t rt (fun i ri nx yy => nx (j i ri yy))⟩
  · intro h u e a m
    obtain ⟨v,s,n,g⟩ := h u e m
    exact n (a v s (fun t rt j => g t rt (fun i ri yy =>
      Classical.byContradiction (fun nx => j i ri nx yy))))

/-- Both hull conditions hold at one prescribed x-successor. The failure
    of the boxed copy test is at the preceding c-successor. -/
theorem packed {c x y : A} (cx : c ≠ x) (cy : c ≠ y) (w : World P) :
    ∃ v, rel c w v ∧ ∃ z, rel x v z ∧ B x c (off c) z ∧ H x y c (off c) z ∧
        cp y x z ∧ ¬v.has (Q x (E y x)) := by
  have h := (raw r cx cy w).2.2
  change ¬w.has (Q c (Q x (I (J168.cHPA A c x y) (I (J168.cHBA A c x) (E y x))))) at h
  simp only [box r,imp r,readH r,readB r] at h
  apply Classical.byContradiction
  intro k
  apply h
  intro v e z s p b
  apply Classical.byContradiction
  intro n
  exact k ⟨v,e,z,s,b,p,n,fun all => n (s _ all)⟩

theorem vmI {i x y : A} {w v : World P} (ix : i ≠ x) (iy : i ≠ y) (t : rel i w v)
    (g : w.has i → w.has (L x y)) (b : v.has i) : v.has (L x y) := by
  have h := (raw r ix iy w).1
  change w.has (I (I i (L x y)) (Q i (I i (L x y)))) at h
  simp only [imp r, box r] at h
  exact h g v t b

theorem self {i : A} {w v : World P} (t : rel i w v) (h : w.has i) : v.has i := by
  apply Classical.byContradiction
  intro k
  have d := ne_of_lt (lt_succ_self_pam i)
  exact (bot r w (i+1)).mp (vmI r d d (relSymm r t) (fun u => (k u).elim) h)

theorem active {i x y : A} {w v : World P} (ix : i ≠ x) (iy : i ≠ y) (t : rel i w v)
    (g : w.has i) : inc x y w ↔ inc x y v :=
  ⟨fun h n => h (vmI r ix iy (relSymm r t) (fun _ => n) g),
   fun h n => h (vmI r ix iy t (fun _ => n) (self r t g))⟩

theorem good {i : A} (g : Good i) (w : World P) : w.has i := by
  obtain ⟨d,rfl⟩ := g
  exact w.th (s_cId r _)

theorem vm {i x y : A} {w v : World P} (ix : i ≠ x) (iy : i ≠ y) (t : rel i w v)
    (g : Good i) : inc x y w ↔ inc x y v := active r ix iy t (good r g w)

theorem copy (x y : A) (w : World P) : ∃ v, rel y w v ∧ cp x y v := by
  obtain ⟨c,hc,k⟩ := rich r (Q y (E x y)) (x+y)
  have cx := ne_of_gt (lt_of_le_of_lt (le_add_right_pam _ _) hc)
  have cy := ne_of_gt (lt_of_le_of_lt (show y ≤ x+y by rw [add_comm]; exact le_add_right_pam _ _) hc)
  obtain ⟨v,t,_,_,_,_,_,h⟩ := packed r cy cx w
  apply Classical.byContradiction
  intro bad
  apply h
  apply (k v).mp
  apply self r t
  apply (k w).mpr
  exact (box r _ _ w).mpr fun u e => Classical.byContradiction (fun n => bad ⟨u,e,n⟩)

theorem transfer {x y u : A} {w : World P} (ux : u ≠ x) (uy : u ≠ y) (e : cp x y w) :
    (inc u x w → inc u y w) ∧ (inc x u w → inc y u w) := by
  have h := (raw r uy ux w).2.1
  change w.has (I (I (I (L u y) (L u x))
    (I (I (L y u) (L x u)) (E x y))) (E x y)) at h
  simp only [imp r] at h
  exact ⟨fun a b => e (h (fun f _ => (a (f b)).elim)),
    fun a b => e (h (fun _ f => (a (f b)).elim))⟩

#print axioms packed
#print axioms copy
#print axioms transfer
end Mid
