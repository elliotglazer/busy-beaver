import MSupport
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
variable (k : SPA.CodeKit M)
include r
theorem reflAgree (e a : A) : agree P e a a :=
  (agreeIff r).mpr fun _ _ => Iff.rfl

theorem joinImp {e a b c d : A} (h : agree P e a c) (j : agree P e b d) :
    agree P e (I a b) (I c d) := by
  apply (agreeIff r).mpr
  intro w g
  rw [imp r,imp r]
  exact imp_congr ((agreeIff r).mp h w g) ((agreeIff r).mp j w g)

theorem joinBox {e a b i : A} (h : agree P (dia i e) a b) :
    agree P e (Q i a) (Q i b) := by
  apply (agreeIff r).mpr
  intro w g
  rw [box r,box r]
  exact forall_congr' fun v => imp_congr_right fun t =>
    (agreeIff r).mp h v ((diaEval r v i e).mpr ⟨w,relSymm r t,g⟩)

theorem renCong (x t a e : A) (ha : k.clean a) (sa : Safe a) (ht : a < t)
    (he : support P x t e) : agree P e (val a) (val (k.ren x t a)) := by
  have hd : PADef1 (fun c : A => k.clean c → Safe c → c < t → ∀ H, support P x t H →
      agree P H (val c) (val (k.ren x t c))) := by
    have pc := paFun_proj (M := M) (0 : Fin 1)
    have pH := paFun_proj (M := M) (Fin.last 1)
    have pa := paFun_weaken pc
    refine paDef_imp (k.defClean pc) (paDef_imp (defSafe pc) (paDef_imp (paDef_lt pc (paFun_const t)) ?_))
    refine paDefN_congr (fun xs => ?_) (paDef_all (paDef_imp (defSupport r x t pH)
      (defAgree r pH (defVal pa) (defVal (k.defRen (paFun_const x) (paFun_const t) pa)))))
    simp only [Fin.snoc_last,Fin.init_snoc]
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a ha sa ht e he
  · intro c hc _ _ _ g _
    rw [k.renSmall x t hc]; exact reflAgree r _ _
  · intro b c ib ic h s g f hf
    obtain ⟨hb,hc⟩ := (k.cleanI b c).mp h
    obtain ⟨sb,sc⟩ := (safeI b c).mp s
    rw [k.renI,valI,valI]
    exact joinImp r (ib hb sb (lt_trans (left_lt_cIP b c) g) f hf)
      (ic hc sc (lt_trans (right_lt_cIP b c) g) f hf)
  · intro z c ic h s g f hf
    rw [k.renQ]; split
    · exact reflAgree r _ _
    · next hz =>
      have hzt := ne_of_lt (lt_trans (right_lt_cQP z c) g)
      obtain ⟨gz,sc⟩ := (safeQ z c).mp s
      rw [valQ,valQ]
      exact joinBox r (ic ((k.cleanQ z c).mp h) sc (lt_trans (body_lt_cQP z c) g)
        (dia z f) (supportDia r hz hzt gz hf))
  · intro i j h _ g f hf
    have hij := (k.cleanM i j).mp h
    have hit := ne_of_lt (lt_trans (left_lt_cMP i j) g)
    have hjt := ne_of_lt (lt_trans (right_lt_cMP i j) g)
    rw [k.renM,valM,valM]
    by_cases hi : i=x
    · subst i
      rw [ite_eq_left rfl,ite_eq_right hij.symm]
      exact (hf j hij.symm hjt).1
    · rw [ite_eq_right hi]; split
      · next hj => subst j; exact (hf i hi hit).2
      · exact reflAgree r _ _
  · intro i j h; exact (k.cleanE i j h).elim

theorem viaCopy {x t a : A} {w : World P} (ha : k.clean a) (sa : Safe a) (ht : a < t)
    (e : cp x t w) (g : w.has x) : w.has (val a) ↔ w.has (val (k.ren x t a)) :=
  (agreeIff r).mp (renCong r k x t a _ ha sa ht (supportCopy r x t)) w
    ((bondIff r w).mpr ⟨e,g⟩)

theorem viaBack {x t a : A} {w : World P} (ha : k.clean a) (sa : Safe a) (ht : a < t)
    (e : cp t x w) (g : w.has t) : w.has (val a) ↔ w.has (val (k.ren x t a)) :=
  (agreeIff r).mp (renCong r k x t a _ ha sa ht (supportBack r x t)) w
    ((bondIff r w).mpr ⟨e,g⟩)

#print axioms renCong
#print axioms viaBack
end Mid
