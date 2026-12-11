import TickPred

open FirstOrder FirstOrder.Language
open ZfcIndependentTm.Sigma1
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
namespace Tick166
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
noncomputable section

variable {b : PAM M → PAM M → Prop} {c u p L m i : PAM M}

theorem Stop.prepend (h : Stop b (c+1) u L) (hb : b (c+1) u) (w : A) :
    Stop b c w (L+1) := by
  right
  rcases h with h | ⟨n, hlt, hle, hn⟩
  · subst u
    exact ⟨c+1, lt_succ_self_pam _, add_le_add_pam le_rfl ⟨L, add_comm _ _⟩, hb⟩
  · refine ⟨n, lt_trans (lt_succ_self_pam _) hlt, ?_, hn⟩
    rw [show c + (L+1) = c + 1 + L by ring]
    exact hle

theorem Fast.next (h : Fast b p L) (a : Clock b) {q : A} (hp : q ≤ B p) :
    Fast b q (L+1) := by
  intro c w hw hb
  rcases eq_or_lt_of_le (zero_le_pam w) with hw0|hw0
  · exact Or.inl hw0.symm
  obtain ⟨u, hu, hb'⟩ := a.dec c w hw0 hb
  exact (h _ u (Breflect (hu.trans (hw.trans hp))) hb').prepend hb' w

theorem selfFast (a : Clock b) : ∀ t, Fast b t t := by
  refine ind (dFast a.defB DefinableFun1.id DefinableFun1.id) ?_ ?_
  · exact fun _ _ h _ => Or.inl (le_zero_iff_pam.mp h)
  · exact fun t ih => ih.next a (Bsucc t)

theorem Clear.next (h : Clear b p) (a : Clock b) : Clear b (B p) :=
  fun c hb => h (c+1) (a.shift c p hb)

theorem Fast.up (h : Fast b p L) (a : Clock b) : Fast b (B p) (L+1) :=
  h.next a le_rfl

theorem Near.clear (h : Near b m i p) : Clear b p := by
  intro c hb
  exact not_lt_zero_pam _ (h c p 0 (zero_le_pam _) (add_zero _) hb).1

theorem Near.triple (h : Near b m i p) (a : Clock b) (hp : 4*m ≤ p) :
    Near b m (i+1) (B (B (B p))) := by
  intro c w j hj hw hb
  rcases eq_zero_or_exists_succ j with rfl | ⟨j', rfl⟩
  · rw [add_zero] at hw
    subst w
    exact False.elim ((((h.clear.next a).next a).next a) c hb)
  rcases eq_zero_or_exists_succ j' with rfl | ⟨k, rfl⟩
  · rw [zero_add, diagonalOne] at hw
    have he := (add_right_inj_pam _).mp hw
    rw [he] at hb
    exact False.elim ((h.clear.next a) (c+1) (a.mp c (B p) hb))
  rw [show k+1+1 = k+2 by ring] at hw hj
  have hk := (le_add_right_pam k 2).trans hj
  obtain ⟨z, hz⟩ := hk.trans hp
  have hpz : z+k = p := (add_comm _ _).trans hz
  rw [← hpz, diagonalThree] at hw
  have he := (add_right_inj_pam _).mp hw
  rw [he] at hb
  have hb' := a.ax c z k hb
  obtain ⟨hki, hs⟩ := h (c+1) z k hk hpz hb'
  rw [show 2*(i+1) = 2*i+2 by ring, show k+1+1 = k+2 by ring, ← add_assoc m i 1]
  exact ⟨add_lt_add_right_pam hki _, hs.prepend hb' _⟩

theorem Inv.next (h : Inv b m i) (a : Clock b) : Inv b m (i+1) := by
  obtain ⟨p, hp, hf, hn⟩ := h
  refine ⟨B (B (B p)), ((hp.trans (Ble _)).trans (Ble _)).trans (Ble _), ?_, hn.triple a hp⟩
  rw [show m+3*(i+1) = m+3*i+1+1+1 by ring]
  exact ((hf.up a).up a).up a

theorem Inv.start (h : Clear b p) (hp : 4*m ≤ p) (hf : Fast b p m) : Inv b m 0 := by
  refine ⟨p, hp, by simpa using hf, ?_⟩
  intro c w j _ he hb
  rw [mul_zero, add_zero]
  refine ⟨?_, hf c w ⟨j, he⟩ hb⟩
  rcases eq_or_lt_of_le (zero_le_pam j) with rfl | hj
  · rw [add_zero] at he
    exact False.elim (h c (he ▸ hb))
  exact hj

theorem Bdouble {x y : A} (h : x ≤ y) : x+x+1 ≤ B y :=
  (add_le_add_pam (add_le_add_pam h h) le_rfl).trans (Blower y)

theorem initFive (a : Clock b) {t : A} (h : Clear b t) : Inv b (t+5) 0 := by
  have hf := selfFast a t
  refine Inv.start (((((h.next a).next a).next a).next a).next a) ?_ ?_
  · refine le_trans ?_ (Bdouble (Bdouble (Bdouble (Bdouble (Blower t)))))
    exact ⟨28*t+11, by ring⟩
  · rw [show t+5 = t+1+1+1+1+1 by ring]
    exact (((((hf.up a).up a).up a).up a).up a)

theorem returnAhead (a : Clock b) (hf : Fast b p (m+3*m)) (hn : Near b m m p)
    {c j : A} (pos : 0 < c) (he : c+j = p) (hb : b c 0) :
    ∃ n, c < n ∧ n ≤ p ∧ b n 0 := by
  have hbc := a.reload _ hb
  have step {L : A} (hle : L ≤ j) (hs : Stop b c c L) :
      ∃ n, c < n ∧ n ≤ p ∧ b n 0 := by
    rcases hs with e | ⟨n, hcn, hn, hbn⟩
    · exact False.elim (ne_of_gt pos e)
    exact ⟨n, hcn, hn.trans ((add_le_add_pam (le_refl c) hle).trans (le_of_eq he)), hbn⟩
  rcases le_total j (4*m) with h | h
  · obtain ⟨hj, hs⟩ := hn c c j h he hbc
    exact step (by rw [← two_mul]; exact le_of_lt hj) hs
  · exact step (by rw [show m+3*m=4*m by ring]; exact h) (hf c c ⟨j,he⟩ hbc)

theorem noSeed (a : Clock b) (h : Inv b m m) (hm : 6 ≤ 4*m) : False := by
  obtain ⟨p, hp, hf, hn⟩ := h
  have hgap : ∀ j : A, ∀ c : A, 0 < c → c+j = p → ¬ b c 0 := by
    refine pa_strong_induction pam_models_PA (dGap a.defB p) ?_
    intro j ih c pos he hb
    obtain ⟨n, hcn, ⟨k, hk⟩, hbn⟩ := returnAhead a hf hn pos he hb
    have hkj : k < j := by
      by_contra hbad
      have : c+j < n+k := lt_of_lt_of_le (add_lt_add_right_pam hcn j)
        (add_le_add_pam le_rfl (le_of_not_gt hbad))
      rw [he, hk] at this
      exact (lt_irrefl _) this
    exact ih k ((ltA_pam_iff _ _).mpr hkj) n (lt_trans pos hcn) hk hbn
  obtain ⟨j, hj⟩ := hm.trans hp
  have pos : (0 : A) < 6 := show (0 : A)+1 ≤ 6 from ⟨5, by ring⟩
  exact hgap j 6 pos hj a.seed

theorem clockHits (a : Clock b) (t : A) : ∃ c, b c t := by
  by_contra h
  have hclear : Clear b t := fun c hct => h ⟨c,hct⟩
  have hi := ind (dInv a.defB (t+5)) (initFive a hclear) (fun _ ih => ih.next a)
  exact noSeed a (hi (t+5)) ⟨4*t+14, by ring⟩

#print axioms clockHits
end
end Tick166
