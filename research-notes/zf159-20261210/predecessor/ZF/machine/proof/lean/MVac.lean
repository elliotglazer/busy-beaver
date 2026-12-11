import MRen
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

def stable (P : A → Prop) (i p : A) := P (I i (I (val p) (Q i (val p))))

include r

theorem stableIff {i p : A} : stable P i p ↔
    ∀ w v : World P, rel i w v → w.has i → (w.has (val p) ↔ v.has (val p)) := by
  refine ⟨fun g w v t iw => ?_, fun h => ?_⟩
  · exact ⟨fun h => t _ (w.mp (w.mp (w.th g) iw) h),
      fun h => relSymm r t _ (v.mp (v.mp (v.th g) (self r t iw)) h)⟩
  apply valid r
  intro w
  rw [imp r,imp r,box r]
  exact fun i0 p0 v t => (h w v t i0).mp p0

theorem stableBox {j i p : A} (hp : k.clean p) (sp : Safe p) (gj : Good j)
    (fi : i = j ∨ k.nf i p)
    (ih : ∀ a x, k.depth a = k.depth p → k.clean a → Safe a → k.nf x a → stable P x a) :
    stable P i (Q j p) := by
  apply valid r
  intro w
  rw [imp r,imp r,valQ,box r i]
  intro iw e v t
  rw [box r]
  intro u h
  apply Classical.byContradiction
  intro np
  let g := I (negCode 0 (val p)) (dia j (both i (dia i (Q j (val p)))))
  have gu : u.has g := (imp r _ _ _).mpr (fun _ => (diaEval r _ _ _).mpr
    ⟨v,relSymm r h,(bothEval r _ _ _).mpr
     ⟨self r t iw,(diaEval r _ _ _).mpr ⟨w,relSymm r t,e⟩⟩⟩)
  obtain ⟨z,hz,ez⟩ := rich r g (I p (I i j))
  have pz := lt_trans (left_lt_cIP _ _) hz
  have iz := ne_of_lt (lt_trans (left_lt_cIP _ _) (lt_trans (right_lt_cIP _ _) hz))
  have jz := ne_of_lt (lt_trans (right_lt_cIP _ _) (lt_trans (right_lt_cIP _ _) hz))
  have fz := k.nfOfUnused z p hp (cUsesVarA_of_le (le_of_lt pz))
  obtain ⟨d,hd,ed⟩ := copy r j z u
  have zu := (ez u).mpr gu
  have zd := self r hd zu
  have nd : ¬d.has (val p) := fun a => np
    (((stableIff r).mp (ih p z rfl hp sp fz) u d hd zu).mpr a)
  let q := k.ren j z p
  have nqd : ¬d.has (val q) := fun a => nd ((viaCopy r k hp sp pz ed (good r gj d)).mpr a)
  obtain ⟨hq,dq⟩ := k.renFacts j z p hp pz
  have sq := safeRen k j z p hp sp
  have fqi := k.renNf j z i p hp iz fi
  have fqj := k.renNf j z j p hp jz (.inl rfl)
  have qi := (stableIff r).mp (ih q i dq hq sq fqi)
  have qj := (stableIff r).mp (ih q j dq hq sq fqj)
  obtain ⟨s,rs,bs⟩ := (diaEval r _ _ _).mp
    ((imp r _ _ _).mp ((ez d).mp zd) ((neg r _ _ _).mpr nd))
  obtain ⟨si,ds⟩ := (bothEval r _ _ _).mp bs
  obtain ⟨a,ra,ba⟩ := (diaEval r _ _ _).mp ds
  obtain ⟨y,ry,ey⟩ := copy r z j a
  have py := ry _ ba
  have zy : y.has z := (ez y).mpr ((imp r _ _ _).mpr
    (fun h => False.elim ((neg r _ _ _).mp h py)))
  have qy := (viaBack r k hp sp pz ey zy).mp py
  have qa := (qj a y ry (good r gj a)).mpr qy
  have qs := (qi s a ra si).mpr qa
  exact nqd ((qj d s rs (good r gj d)).mpr qs)

theorem stableAll (v a : A) (ha : k.clean a) (sa : Safe a) (hv : k.nf v a) :
    stable P v a := by
  have hd : PADef1 (fun n : A => ∀ c i, k.depth c = n → k.clean c → Safe c →
      k.nf i c → stable P i c) := by
    have n := paFun_weaken (paFun_weaken (paFun_proj (M := M) (0 : Fin 1)))
    have c := paFun_weaken (paFun_proj (M := M) (Fin.last 1))
    have i := paFun_proj (M := M) (Fin.last 2)
    have d := r.defP (paFun_cIA i (paFun_cIA (defVal c) (paFun_cQA i (defVal c))))
    refine paDefN_congr (fun xs => ?_) (paDef_all (paDef_all
      (paDef_imp (paDef_eq (k.defDepth c) n) (paDef_imp (k.defClean c)
       (paDef_imp (defSafe c) (paDef_imp (k.defNf i c) d))))))
    simp only [Fin.init_snoc,Fin.snoc_last,stable]
  refine strong_ind1 hd (fun n ih => ?_) (k.depth a) a v rfl ha sa hv
  intro c
  refine SPA.codeShape (T := fun w => ∀ i, k.depth w = n → k.clean w → Safe w →
    k.nf i w → stable P i w) c ?_ ?_ ?_ ?_ ?_
  · intro w hw i _ h _ _
    apply (stableIff r).mpr
    intro u t _ _
    rcases (k.cleanSmall hw).mp h with rfl|rfl
    · rw [val0]; exact iff_of_true (u.th r.ax0) (t.th r.ax0)
    · rw [valF]; exact (bot r u 0).trans (bot r t 0).symm
  · intro b w ib hn h s g
    obtain ⟨hb,hw⟩ := (k.cleanI b w).mp h
    obtain ⟨sb,sw⟩ := (safeI b w).mp s
    obtain ⟨vb,vw⟩ := (k.nfI ib b w).mp g
    rw [k.depthI] at hn
    have hs : k.depth b + k.depth w < n := hn ▸ lt_succ_self_pam _
    have hbn := lt_of_le_of_lt (le_add_right_pam _ _) hs
    have hwn := lt_of_le_of_lt (le_add_right_pam _ _) (show k.depth w + k.depth b < n by
      rw [add_comm]; exact hs)
    apply (stableIff r).mpr
    intro u t j z
    rw [valI,imp r,imp r]
    exact imp_congr ((stableIff r).mp (ih _ hbn b ib rfl hb sb vb) _ _ j z)
      ((stableIff r).mp (ih _ hwn w ib rfl hw sw vw) _ _ j z)
  · intro z b i hn h s g
    rw [k.depthQ] at hn
    have hbn : k.depth b < n := hn ▸ lt_succ_self_pam _
    obtain ⟨gz,sb⟩ := (safeQ z b).mp s
    exact stableBox r k ((k.cleanQ z b).mp h) sb gz ((k.nfQ i z b).mp g) (ih _ hbn)
  · intro x y i _ _ _ g
    obtain ⟨ix,iy⟩ := (k.nfM i x y).mp g
    apply (stableIff r).mpr
    intro u t e a0
    rw [valM,incL,incL]
    exact not_congr (active r ix iy e a0)
  · intro x y _ _ h
    exact (k.cleanE x y h).elim

theorem vac (i p : A) (w v : World P) (hp : k.clean p) (sp : Safe p) (hf : k.nf i p)
    (t : rel i w v) (iw : w.has i) : w.has (val p) ↔ v.has (val p) :=
  (stableIff r).mp (stableAll r k i p hp sp hf) w v t iw

include k in
theorem commute (x y h : A) (w : World P) (gx : Good x) (gy : Good y) :
    w.has (Q x (Q y (val (tr h)))) → w.has (Q y (Q x (val (tr h)))) := by
  intro e
  rw [box r]
  intro v rwv
  have p := vac r k y (Q x (Q y (tr h))) w v
    ((k.cleanQ _ _).mpr ((k.cleanQ _ _).mpr (cleanTr k h)))
    ((safeQ _ _).mpr ⟨gx,(safeQ _ _).mpr ⟨gy,safeTr h⟩⟩)
    ((k.nfQ _ _ _).mpr (.inr ((k.nfQ _ _ _).mpr (.inl rfl)))) rwv (good r gy w)
  rw [valQ,valQ] at p
  exact (box r _ _ _).mpr fun u t => relRefl r y u _ (t _ (p.mp e))

#print axioms stableBox
#print axioms vac
#print axioms commute
end Mid
