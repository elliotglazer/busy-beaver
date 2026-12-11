import SPASupport
import SPACode
noncomputable section
namespace SPA
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "cI" => cIA A
local notation "cQ" => cQA A
local notation "cE" => cEA A
local notation "cM" => cMA A
local notation "cF" => cFA A
local notation "cAnd" => cAndA
local notation "cCoreQ" => cCoreQA A
local notation "cHB" => cHBA A
local notation "cHS" => cHSA A
local notation "cHP" => cHPA A
local notation "cVMQ" => cVMQA A
local notation "cA34Q" => cA34QA A

theorem codeShape {T : A → Prop} (a : A)
    (h0 : ∀ c, c < 4 → T c) (hi : ∀ b c, T (cI b c)) (hq : ∀ z c, T (cQ z c))
    (hm : ∀ i j, T (cM i j)) (he : ∀ i j, T (cE i j)) : T a := by
  by_cases h : a < 4
  · exact h0 a h
  rcases code_casesA (le_of_not_gt h) with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
  · rw [e]; exact hi _ _
  · rw [e]; exact hq _ _
  · rw [e]; exact hm _ _
  · rw [e]; exact he _ _

variable {P : PAM M → Prop} (r : Rules P) (s : Fresh P) (k : CodeKit M)
include r s

theorem renCongr (x t a e : A) (ha : k.clean a) (ht : a < t) (he : Supports P x t e) :
    eqAt P e a (k.ren x t a) := by
  have hd : PADef1 (fun c : A => k.clean c → c < t → ∀ H, Supports P x t H →
      eqAt P H c (k.ren x t c)) := by
    have pc := paFun_proj (M := M) (0 : Fin 1)
    have pH := paFun_proj (M := M) (Fin.last 1)
    have pa := paFun_weaken pc
    refine paDef_imp (k.defClean pc) (paDef_imp (paDef_lt pc (paFun_const t)) ?_)
    refine paDefN_congr (fun xs => ?_) (paDef_all (paDef_imp (defSupports r x t pH)
      (defEqAt r pH pa (k.defRen (paFun_const x) (paFun_const t) pa))))
    simp only [Fin.snoc_last,Fin.init_snoc]
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a ha ht e he
  · intro c hc _ _ H _
    rw [k.renSmall x t hc]; exact eqSame r s _ _
  · intro b c ib ic h g H hH
    obtain ⟨hb,hc⟩ := (k.cleanI b c).mp h
    rw [k.renI]
    exact eqImp r s (ib hb (lt_trans (left_lt_cIP b c) g) H hH)
      (ic hc (lt_trans (right_lt_cIP b c) g) H hH)
  · intro z c ic h g H hH
    rw [k.renQ]; split
    · exact eqSame r s _ _
    · next hz =>
      have hzt := ne_of_lt (lt_trans (right_lt_cQP z c) g)
      exact eqBox r s z (ic ((k.cleanQ z c).mp h) (lt_trans (body_lt_cQP z c) g)
        (dia z H) (supportsDia r s hz hzt hH))
  · intro i j h g H hH
    have hij := (k.cleanM i j).mp h
    have hit := ne_of_lt (lt_trans (left_lt_cMP i j) g)
    have hjt := ne_of_lt (lt_trans (right_lt_cMP i j) g)
    rw [k.renM]
    by_cases hi : i=x
    · subst i
      rw [ite_eq_left rfl,ite_eq_right hij.symm]
      exact eqNeg r s (hH j hij.symm hjt).2
    · rw [ite_eq_right hi]; split
      · next hj => subst j; exact eqNeg r s (hH i hi hit).1
      · exact eqSame r s _ _
  · intro i j h; exact (k.cleanE i j h).elim

/-- A definable strong induction keeping the depth fixed while labels change. -/
theorem vac (v a : A) (ha : k.clean a) (hv : k.nf v a) : stable P v a := by
  have hd : PADef1 (fun n : A => ∀ c i, k.depth c = n → k.clean c → k.nf i c → stable P i c) := by
    have n := paFun_weaken (paFun_weaken (paFun_proj (M := M) (0 : Fin 1)))
    have c := paFun_weaken (paFun_proj (M := M) (Fin.last 1))
    have i := paFun_proj (M := M) (Fin.last 2)
    refine paDefN_congr (fun xs => ?_) (paDef_all (paDef_all
      (paDef_imp (paDef_eq (k.defDepth c) n) (paDef_imp (k.defClean c)
       (paDef_imp (k.defNf i c) (r.defP (paFun_cIA c (paFun_cQA i c))))))))
    simp only [Fin.init_snoc,Fin.snoc_last,stable]
  refine strong_ind1 hd (fun n ih => ?_) (k.depth a) a v rfl ha hv
  intro c
  refine codeShape (T := fun w => ∀ i, k.depth w = n → k.clean w → k.nf i w → stable P i w)
    c ?_ ?_ ?_ ?_ ?_
  · intro w hw i _ h _
    rcases (k.cleanSmall hw).mp h with rfl|rfl
    · exact r.mp (s_cK r _ _) (r.gen i r.ax0)
    · exact s_cExFalso r _
  · intro b w i hn h g
    obtain ⟨hb,hw⟩ := (k.cleanI b w).mp h
    obtain ⟨vb,vw⟩ := (k.nfI i b w).mp g
    rw [k.depthI] at hn
    have hs : k.depth b + k.depth w < n := hn ▸ lt_succ_self_pam _
    have hbn := lt_of_le_of_lt (le_add_right_pam _ _) hs
    have hwn := lt_of_le_of_lt (le_add_right_pam _ _) (show k.depth w + k.depth b < n by
      rw [add_comm]; exact hs)
    exact s_cImp_vacQuant r _ _ _ (ih _ hbn b i rfl hb vb) (ih _ hwn w i rfl hw vw)
  · intro z b i hn h g
    rw [k.depthQ] at hn
    have hb := (k.cleanQ z b).mp h
    have gi := (k.nfQ i z b).mp g
    have hbn : k.depth b < n := hn ▸ lt_succ_self_pam _
    have ib := ih _ hbn
    let H := dia z (dia i (cQ z b))
    obtain ⟨t, ht, hg⟩ := highGuard r s (max (max i z) b) H
    have hbt := (max_lt_iff.mp ht).2
    have hit := ne_of_lt (max_lt_iff.mp (max_lt_iff.mp ht).1).1
    have hzt := ne_of_lt (max_lt_iff.mp (max_lt_iff.mp ht).1).2
    have vb := ib b t rfl hb (k.nfOfUnused t b hb (cUsesVarA_of_le (le_of_lt hbt)))
    obtain ⟨ok',dep⟩ := k.renFacts z t b hb hbt
    have vz := ib (k.ren z t b) z dep ok' (k.renNf z t z b hb hzt (.inl rfl))
    have vi := ib (k.ren z t b) i dep ok' (k.renNf z t i b hb hit gi)
    have co := renCongr r s k z t b _ hb hbt (supportsCopy r s z t)
    have cr := renCongr r s k z t b _ hb hbt (supportsSymm (supportsCopy r s t z))
    have g1 : P (cI (cQ z b) (k.ren z t b)) := pull_box r s t z _ _ vz cr.1
    have gh : P (cI H (k.ren z t b)) :=
      (adj r s z _ _).mp ((adj r s i _ _).mp (s_cComp r (s_cComp r g1 vi) (s_cRM r i _ _ vz)))
    exact (adj r s i _ _).mpr ((adj r s z _ _).mpr
      (pull r s z t H _ hg vb (s_cComp r co.2 (r.mp (s_cB r _ _ _) gh))))
  · intro i j w _ _ g
    obtain ⟨hi,hj⟩ := (k.nfM w i j).mp g
    exact s_cVM r w i j hi hj
  · intro i j _ _ h; exact (k.cleanE i j h).elim

theorem swap (x y a : A) (ha : k.clean a) : P (cAxA5'A A x y a) := by
  have h : stable P x (cQ y (cQ x a)) :=
    vac r s k _ _ ((k.cleanQ _ _).mpr ((k.cleanQ _ _).mpr ha))
      ((k.nfQ _ _ _).mpr (.inr ((k.nfQ _ _ _).mpr (.inl rfl))))
  exact s_cComp r h (s_cRM r x _ _ (s_cRM r y _ _ (allT r s x _)))

#print axioms renCongr
#print axioms vac
#print axioms swap
end SPA
