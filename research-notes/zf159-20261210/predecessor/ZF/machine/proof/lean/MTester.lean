import MFields
import MValues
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
variable (s : Fields P)

include r

theorem markerIff (w : World P) : w.has marker ↔ Mark w := by
  rw [marker,bothEval r,neg r,incL w (T 0) (T 2)]
  exact Iff.rfl

theorem prMark (a : A) : Pr marker P a ↔ ∀ w : World P, Mark w → V a w := by
  rw [prIff r]
  exact forall_congr' (fun w => imp_congr (markerIff r w) Iff.rfl)

theorem keepMark {w v : World P} (a : A) (t : rel (idx a) w v) (m : Mark w) : Mark v := by
  have h0 : idx a ≠ T 0 := idx_ne_T _ (by simpa using SPA.Recode.rc_lt4 (M := M) 0 (by decide))
  have h1 : idx a ≠ T 1 := idx_ne_T _ (by simpa using SPA.Recode.rc_lt4 (M := M) 1 (by decide))
  have h2 : idx a ≠ T 2 := idx_ne_T _ (by simpa using SPA.Recode.rc_lt4 (M := M) 2 (by decide))
  exact ⟨(vm r h0 h1 t (goodIdx a)).mp m.1,fun z => m.2 ((vm r h0 h2 t (goodIdx a)).mpr z)⟩

omit r in
theorem vn {i j : A} (h : i ≠ j) (w : World P) :
    V (L i j) w ↔ ¬inc (idx j) (idx i) w := by
  rw [V,trM,ite_eq_right h,valM,incL]

theorem ve (i j : A) (w : World P) :
    V (E i j) w ↔ ¬w.has (val (trTester (idx i) (idx j))) := by
  rw [V,trE,vnot r]

theorem vpos (x y : A) (w : World P) : w.has (val (trPos x y)) ↔ inc x y w := by
  rw [trPos,vnot r,valM]
  exact Iff.rfl

theorem vtest (x y : A) (w : World P) :
    w.has (val (trTester x y)) ↔ ∀ v, rel testLabel w v →
      (inc x testLabel v → inc y testLabel v) ∧ (inc testLabel x v → inc testLabel y v) := by
  rw [trTester,valQ,box r]
  refine forall_congr' (fun v => imp_congr Iff.rfl ?_)
  rw [vand r]
  simp only [valI,imp r,valBot r,valM,inc]

theorem oldVM {a d h : A} (ad : a ≠ d) (ah : a ≠ h) (w : World P) :
    V (cVMQA A a d h) w := by
  simp only [cVMQA,vi r,vq r]
  intro m v t
  by_cases e : d=h
  · rw [V,trM,ite_eq_left e,val0]; exact v.th r.ax0
  · exact (vn e v).mpr (fun n => (vn e w).mp m ((vm r (idx_ne ah) (idx_ne ad) t (goodIdx a)).mpr n))

include s

theorem adj {i j : A} {w : World P} (e : cp (idx i) (idx j) w) :
    w.has (val (trTester (idx i) (idx j))) := by
  apply (vtest r _ _ w).mpr
  intro v t
  have k := s.copyStep _ _ _ _ _ (idx_ne_testLabel i).symm (idx_ne_testLabel j).symm
    (goodIdx i) goodTestLabel e t
  exact ⟨k.1.mp,k.2.mp⟩

theorem useTest {i j k : A} {w : World P}
    (h : w.has (val (trTester (idx i) (idx j)))) (ki : k ≠ i) (kj : k ≠ j) :
    (inc (idx i) (idx k) w → inc (idx j) (idx k) w) ∧
    (inc (idx k) (idx i) w → inc (idx k) (idx j) w) := by
  obtain ⟨v,t,e⟩ := copy r (idx k) testLabel w
  have z := (vtest r _ _ w).mp h v t
  have hi := s.bilateral _ _ _ _ (idx_ne (Ne.symm ki)) (idx_ne_testLabel i) e (good r (goodIdx k) v)
  have hj := s.bilateral _ _ _ _ (idx_ne (Ne.symm kj)) (idx_ne_testLabel j) e (good r (goodIdx k) v)
  have walk := fun a b => vm r (idx_ne_testLabel a).symm (idx_ne_testLabel b).symm t goodTestLabel
  exact ⟨fun u => (walk j k).mpr (hj.2.mpr (z.1 (hi.2.mp ((walk i k).mp u)))),
    fun u => (walk k j).mpr (hj.1.mpr (z.2 (hi.1.mp ((walk k i).mp u))))⟩

theorem oldA2 (d h : A) (w : World P) : V (cAxA2A A d h) w := by
  simp only [cAxA2A,vi r,vq r,ve r,vf r]
  intro z
  obtain ⟨v,t,e⟩ := copy r (idx d) (idx h) w
  exact z v t (adj r s e)

theorem oldA34 {a d h : A} (ad : a ≠ d) (ah : a ≠ h) (w : World P) :
    V (cA34QA A a d h) w := by
  simp only [cA34QA,vi r,vq r,ve r,vf r,vn ah,vn ad,vn (Ne.symm ah),vn (Ne.symm ad)]
  intro z j
  have k : ∀ v, rel (idx a) w v →
      (inc (idx d) (idx a) v → inc (idx h) (idx a) v) ∧
      (inc (idx a) (idx d) v → inc (idx a) (idx h) v) :=
    fun v t => useTest r s (s.testStable a d h w v ad ah t j) ad ah
  exact z (fun v t n u => n ((k v t).1 u)) (fun v t n u => n ((k v t).2 u))

#print axioms keepMark
#print axioms useTest
#print axioms oldA2
#print axioms oldA34
end Mid
