import MRaw
import OpenNightTr
import SPACode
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
local notation "K" => SPA.codeKit M
set_option maxRecDepth 4096

/-- The three semantic inputs to the restoration proof. -/
structure HullBase (P : A → Prop) : Prop where
  relRefl : ∀ (i : A) (w : World P), rel i w w
  bilateral : ∀ (x y u : A) (w : World P), u ≠ x → u ≠ y → cp x y w → w.has x →
    (inc x u w ↔ inc y u w) ∧ (inc u x w ↔ inc u y w)
  vac : ∀ (i p : A) (w v : World P), (SPA.codeKit M).clean p → Safe p → (SPA.codeKit M).nf i p →
    rel i w v → w.has i → (w.has (val p) ↔ v.has (val p))

namespace HullAux
variable (l : HullBase P)

def path : List A → World P → World P → Prop
  | [], w,v => w = v
  | i::is, w,v => ∃ t, rel i w t ∧ path is t v

def back : List A → A → A
  | [], p => p
  | i::is, p => back is (dia i p)

include r
theorem evBack (is : List A) (p : A) (w : World P) :
    w.has (back is p) ↔ ∃ v, path is v w ∧ v.has p := by
  induction is generalizing p with
  | nil => simp [back,path]
  | cons i is ih =>
    rw [back,ih]
    constructor
    · rintro ⟨t,h,ht⟩
      obtain ⟨u,e,hu⟩ := (diaEval r _ _ _).mp ht
      exact ⟨u,⟨t,relSymm r e,h⟩,hu⟩
    · rintro ⟨u,⟨t,e,h⟩,hu⟩
      exact ⟨t,h,(diaEval r _ _ _).mpr ⟨u,relSymm r e,hu⟩⟩

theorem pathVM {x u : A} {is : List A} {w v : World P}
    (ix : x ∉ is) (iu : u ∉ is) (e : path is w v) (gs : ∀ i ∈ is, Good i) :
    inc x u w ↔ inc x u v := by
  induction is generalizing w with
  | nil => unfold path at e; rw [e]
  | cons i is ih =>
    obtain ⟨t,h,h'⟩ := e
    simp only [List.mem_cons,not_or] at ix iu
    exact (vm r (Ne.symm ix.1) (Ne.symm iu.1) h (gs i (by simp))).trans
      (ih ix.2 iu.2 h' (fun a ha => gs a (by simp [ha])))

theorem richList (p : A) (xs : List A) :
    ∃ z, (∀ i ∈ xs, i < z) ∧ ∀ w : World P, w.has z ↔ w.has p := by
  have bound : ∀ ys : List A, ∀ i ∈ ys, i ≤ ys.foldr max 0 := by
    intro ys
    induction ys with
    | nil => simp
    | cons j js ih =>
      intro i hi
      rw [List.foldr]
      rcases List.mem_cons.mp hi with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih _ h) (le_max_right _ _)
  obtain ⟨z,hz,h⟩ := rich r p (xs.foldr max 0)
  exact ⟨z,fun i hi => lt_of_le_of_lt (bound xs i hi) hz,h⟩

include l
/-- Transport along arbitrary finite paths of good moves. Only the
    incidence orientation used in the restored hull is required. -/
theorem congrPath {x y u : A} {is : List A} {w v : World P}
    (ux : u ≠ x) (uy : u ≠ y) (ix : x ∉ is) (iy : y ∉ is)
    (e : path is w v) (c : cp x y w) (gx : w.has x) (gs : ∀ i ∈ is, Good i) :
    inc u x v ↔ inc u y v := by
  by_cases iu : u ∈ is
  case neg =>
    exact (pathVM r iu ix e gs).symm.trans
      ((l.bilateral x y u w ux uy c gx).2.trans (pathVM r iu iy e gs))
  let guard := both (negCode 0 (E x y)) x
  have ev : v.has (back is guard) :=
    (evBack r _ _ _).mpr ⟨w,e,(bothEval r _ _ _).mpr ⟨(neg r _ _ _).mpr c,gx⟩⟩
  obtain ⟨z,hz,zp⟩ := richList r (back is guard) (x::y::u::is)
  have zx : z ≠ x := ne_of_gt (hz x (by simp))
  have zy : z ≠ y := ne_of_gt (hz y (by simp))
  have zu : z ≠ u := ne_of_gt (hz u (by simp))
  have iz : z ∉ is := fun h => (lt_irrefl z) (hz z (by simp [h]))
  obtain ⟨t,rt,ez⟩ := copy r u z v
  have zv := (zp v).mpr ev
  have zt := self r rt zv
  obtain ⟨s,rs,hs⟩ := (evBack r is guard t).mp ((zp t).mp zt)
  obtain ⟨es,gsx⟩ := (bothEval r _ _ _).mp hs
  have copyS : cp x y s := (neg r _ _ _).mp es
  have move : ∀ a, a ≠ u → a ≠ z → a ∉ is → (inc u a v ↔ inc z a s) := by
    intro a au az ia
    exact (active r zu az.symm rt zv).trans
      ((l.bilateral u z a t au az ez (good r (gs u iu) t)).1.trans (pathVM r iz ia rs gs).symm)
  exact (move x ux.symm zx.symm ix).trans
    ((l.bilateral x y z s zx zy copyS gsx).2.trans (move y uy.symm zy.symm iy).symm)

#print axioms congrPath
end HullAux
end Mid
