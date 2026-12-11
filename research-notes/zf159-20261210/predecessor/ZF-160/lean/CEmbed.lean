/- Semantic audit of translation of all arithmetic CGB2Calc derivations.
   Raw assumptions describe classical symmetric frames with the literal G axioms.
   There is no completeness step inside this file. -/
import CTags
namespace ChimeTags
open ConjectureMachines.Zf173.CGB2Calc Chime ChimeAudit
variable {W : Type} {f : Frame W}
set_option maxHeartbeats 1400000

def val (f : Frame W) (n : Nat) := ev f (tr n).form

theorem vi (a b : Nat) (w : W) : val f (cI a b) w ↔ (val f a w → val f b w) := by
  unfold val; rw [gi]; exact Iff.rfl

theorem vq (i a : Nat) (w : W) :
    val f (cQ i a) w ↔ ∀ v, f.r (idx i) w v → val f a v := by
  unfold val; rw [gq]; exact Iff.rfl

theorem vn {i j : Nat} (h : i ≠ j) (w : W) : val f (cM i j) w ↔ ¬f.m (idx j) (idx i) w := by
  unfold val; rw [gm,ite_eq_right h]; exact Iff.rfl

theorem ve (i j : Nat) (w : W) :
    val f (cE i j) w ↔ ¬ev f (tester (idx i) (idx j)).form w := by
  unfold val; rw [ge]; exact Iff.rfl

theorem vf (w : W) : val f cF w ↔ False := by unfold val; rw [g2]; exact Iff.rfl

theorem adj (l : Raw f) {i j : Nat} {w : W} (mw : f.m p q w)
    (e : f.e (idx i) (idx j) w) :
    ev f (tester (idx i) (idx j)).form w := by
  intro v r
  have a : path f [s] w v := ⟨v,r,rfl⟩
  have h : ∀ b, rel f b (idx i) s v ↔ rel f b (idx j) s v := fun b =>
    congrPath (laws l) b (Ne.symm (it i)) (Ne.symm (it j)) (by simp [it]) (by simp [it])
      a e ((safe l i).1 _) (safe l i).2.1 (safe l i).2.2 mw
      (by simp [SafePath,ss l])
  exact (evCon (laws l) v _ _).mpr ⟨(h true).mp,(h false).mp⟩

theorem useTest (l : Raw f) {i j k : Nat} {w : W} (mw : f.m p q w)
    (h : ev f (tester (idx i) (idx j)).form w) (ki : k ≠ i) (kj : k ≠ j) :
    (f.m (idx i) (idx k) w → f.m (idx j) (idx k) w) ∧
    (f.m (idx k) (idx i) w → f.m (idx k) (idx j) w) := by
  obtain ⟨v,r,e⟩ := copy (laws l) (idx k) s mw
  have mv := safeMove (laws l) (ss l) r mw
  have z := (evCon (laws l) v _ _).mp (h v r)
  have g := (safe l k).1
  have hI := bilateral (laws l) false (diff (Ne.symm ki)) (it i) e
    (g _) (safe l k).2.1 (safe l k).2.2 mv
  have hJ := bilateral (laws l) false (diff (Ne.symm kj)) (it j) e
    (g _) (safe l k).2.1 (safe l k).2.2 mv
  have hI' := bilateral (laws l) true (diff (Ne.symm ki)) (it i) e
    (g _) (safe l k).2.1 (safe l k).2.2 mv
  have hJ' := bilateral (laws l) true (diff (Ne.symm kj)) (it j) e
    (g _) (safe l k).2.1 (safe l k).2.2 mv
  have walk := fun a b => vm (laws l) (ss l).1 (Ne.symm (it a)) (Ne.symm (it b)) r
  exact ⟨fun u => (walk j k).mpr (hJ.mpr (z.1 (hI.mp ((walk i k).mp u)))),
    fun u => (walk k j).mpr (hJ'.mpr (z.2 (hI'.mp ((walk k i).mp u))))⟩

theorem rawVM (l : Raw f) {a d h : Nat} (ad : a ≠ d) (ah : a ≠ h) (w : W) :
    val f (cVMQ a d h) w := by
  simp only [cVMQ,vi,vq]
  intro m v r
  by_cases eq : d=h
  · unfold val; rw [gm,ite_eq_left eq]; exact fun x => x
  · exact (vn eq v).mpr (fun mv =>
      (vn eq w).mp m ((vm (laws l) (safe l a).1 (diff ah) (diff ad) r).mpr mv))

theorem rawA (l : Raw f) {a d h : Nat} (ad : a ≠ d) (ah : a ≠ h) {w : W}
    (mw : f.m p q w) : val f (cA34Q a d h) w := by
  simp only [cA34Q,vi,vq,ve,vf,vn ah,vn ad,vn (Ne.symm ah),vn (Ne.symm ad)]
  intro z j
  have k : ∀ v, f.r (idx a) w v →
      (f.m (idx d) (idx a) v → f.m (idx h) (idx a) v) ∧
      (f.m (idx a) (idx d) v → f.m (idx a) (idx h) v) := by
    intro v r
    have g := tests l d h
    have t := vac (laws l) _ g.1 (nfFresh (absent ad ah)) g.2 (safe l a) r mw j
    exact useTest l (safeMove (laws l) (safe l a) r mw) t ad ah
  exact z (fun v r n u => n ((k v r).1 u)) (fun v r n u => n ((k v r).2 u))

theorem bOld (l : Raw f) {a h : Nat} (ah : a ≠ h) (w : W) :
    val f (cHB a h) w ↔ B f (idx h) (idx a) (val f a) w := by
  simp only [cHB,vi,vq,vn ah,vf,B]
  constructor
  · intro z t r u; apply l.dne; intro k
    exact z t r u (fun v s g m => k ⟨v,s,g,m⟩)
  · intro z t r u b
    obtain ⟨v,s,g,m⟩ := z t r u
    exact b v s g m

theorem uOld (l : Raw f) {a d h : Nat} (ad : a ≠ d) (ah : a ≠ h) (w : W) :
    val f (cSubQ a d h) w ↔ U f (idx h) (idx d) (idx a) w := by
  simp only [cSubQ,vi,vq,vn (Ne.symm ad),vn (Ne.symm ah),U]
  exact ⟨fun z v r g => l.dne _ (fun n => z v r n g),fun z v r n g => n (z v r g)⟩

theorem pOld (l : Raw f) {a d h : Nat} (ad : a ≠ d) (ah : a ≠ h) (w : W) :
    val f (cHP a d h) w ↔ P f (idx h) (idx d) (idx a) (val f a) w := by
  simp only [cHP,cHS,vi,vq,vn ah,vf,bOld l ah,uOld l ad ah,P]
  constructor
  · intro z t r u; apply l.dne; intro k
    exact z t r (fun v s g b => k ⟨v,s,g,b⟩) u
  · intro z t r b u
    obtain ⟨v,s,g,m⟩ := z t r u
    exact b v s g m

theorem rawG (l : Raw f) {a d h : Nat} (ad : a ≠ d) (ah : a ≠ h) {w : W}
    (mw : Mark f p q n0 w) : val f (cAxG a d h) w := by
  simp only [cAxG,vi,vf]
  intro z
  have e := z (rawVM l ad ah w) (rawA l ad ah mw.1)
  simp only [cCoreQ,vq,vi,vf,bOld l ah,pOld l ad ah] at e
  obtain ⟨ok,sp,fr⟩ := facts l a
  obtain ⟨v,r,b,u⟩ := restore (laws l) (names l) (tr a) ok sp (safe l h) (safe l d)
    (safe l a) (diff (Ne.symm ah)) (diff (Ne.symm ad)) (fr a (Nat.le_refl _)) (free h) mw
  exact e v r b u

theorem translated (l : Raw f) {n : Nat} (h : CGB2Proof n) :
    ∀ w, Mark f p q n0 w → val f n w := by
  induction h with
  | ax0 => intro w _; unfold val; rw [g0]; exact fun h => h
  | axA16 a d h =>
    intro w _
    simp only [cAxA16,vi,vq,vf]
    intro e n; apply l.dne; intro k
    exact n (fun v r => e v r (fun z => k (z w (l.sym r))))
  | axA5' a d h =>
    intro w m
    simp only [cAxA5',vi,vq]
    exact commute (laws l) (tr h) (facts l h).1 (facts l h).2.1 (safe l d) (safe l a) w m.1
  | axA2 d h =>
    intro w m
    simp only [cAxA2,vi,vq,ve,vf]
    intro z
    obtain ⟨v,r,e⟩ := copy (laws l) (idx d) (idx h) m.1
    exact z v r (adj l (safeMove (laws l) (safe l h) r m.1) e)
  | axA7 a d h u _ =>
    intro w _
    simp only [cAxA7,vi]
    intro r s _
    apply l.dne
    intro n
    exact n (s (r (fun a => False.elim (n a))))
  | axG a d h ad ah => intro w m; exact rawG l ad ah m
  | mp _ _ hi ha => intro w m; exact (vi _ _ _).mp (hi w m) (ha w m)
  | gen d _ ih =>
    intro w m
    exact (vq _ _ _).mpr (fun v r => ih v (go l d r m))

theorem noOldRefutation (l : Raw f) (w : W) : ¬CGB2Inconsistent := by
  intro k
  obtain ⟨u,m⟩ := start l w
  have h := translated l k u m
  unfold val at h
  rw [g1] at h
  exact h

#print axioms adj
#print axioms useTest
#print axioms rawVM
#print axioms rawA
#print axioms bOld
#print axioms uOld
#print axioms pOld
#print axioms vi
#print axioms ve
#print axioms vn
#print axioms rawG
#print axioms translated
#print axioms noOldRefutation
end ChimeTags
