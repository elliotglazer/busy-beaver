import MBi
import SPAVac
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
/-- The premise is itself an internal formula, hence quantified in PA. -/
def agree (P : A → Prop) (e a b : A) := P (I e (I a b)) ∧ P (I e (I b a))
def support (P : A → Prop) (x y e : A) := ∀ u, u ≠ x → u ≠ y →
    agree P e (L x u) (L y u) ∧ agree P e (L u x) (L u y)

include r
theorem defAgree {k : ℕ} {a b e : (Fin k → A) → A}
    (he : PAFunN k e) (ha : PAFunN k a) (hb : PAFunN k b) :
    PADefN k (fun xs => agree P (e xs) (a xs) (b xs)) :=
  paDef_and (r.defP (paFun_cIA he (paFun_cIA ha hb))) (r.defP (paFun_cIA he (paFun_cIA hb ha)))

theorem defSupport {k : ℕ} (x y : A) {e : (Fin k → A) → A} (he : PAFunN k e) :
    PADefN k (fun xs => support P x y (e xs)) := by
  have u := paFun_proj (M := M) (Fin.last k)
  have eh := paFun_weaken he
  refine paDefN_congr (fun xs => ?_) (paDef_all (paDef_imp (paDef_not (paDef_eq u (paFun_const x)))
    (paDef_imp (paDef_not (paDef_eq u (paFun_const y))) (paDef_and
      (defAgree r eh (paFun_cMA (paFun_const x) u) (paFun_cMA (paFun_const y) u))
      (defAgree r eh (paFun_cMA u (paFun_const x)) (paFun_cMA u (paFun_const y)))))))
  simp only [Fin.snoc_last,Fin.init_snoc,support,ne_eq]

theorem agreeIff {e a b : A} :
    agree P e a b ↔ ∀ w : World P, w.has e → (w.has a ↔ w.has b) := by
  refine ⟨fun h w t => ⟨w.mp (w.mp (w.th h.1) t),w.mp (w.mp (w.th h.2) t)⟩,fun h => ?_⟩
  exact ⟨valid r (fun w => (imp r _ _ _).mpr (fun t => (imp r _ _ _).mpr (h w t).mp)),
    valid r (fun w => (imp r _ _ _).mpr (fun t => (imp r _ _ _).mpr (h w t).mpr))⟩

theorem supportIff {e x y : A} :
    support P x y e ↔ ∀ w : World P, w.has e → ∀ u, u ≠ x → u ≠ y →
    (inc x u w ↔ inc y u w) ∧ (inc u x w ↔ inc u y w) := by
  constructor
  · intro h w a u ux uy
    obtain ⟨f,g⟩ := h u ux uy
    exact ⟨not_congr ((agreeIff r).mp f w a),not_congr ((agreeIff r).mp g w a)⟩
  · intro h u ux uy
    constructor
    · apply (agreeIff r).mpr
      intro w a; rw [incL,incL]; exact not_congr (h w a u ux uy).1
    · apply (agreeIff r).mpr
      intro w a; rw [incL,incL]; exact not_congr (h w a u ux uy).2

def bond (x y : A) := both (negCode 0 (E x y)) x
theorem bondIff {x y : A} (w : World P) : w.has (bond x y) ↔ cp x y w ∧ w.has x := by
  rw [bond,bothEval r,neg r];rfl
theorem supportCopy (x y : A) : support P x y (bond x y) := by
  apply (supportIff r).mpr
  intro w h u ux uy
  obtain ⟨e,g⟩ := (bondIff r w).mp h
  exact bilateral r ux uy e g
theorem supportBack (x y : A) : support P x y (bond y x) := by
  apply (supportIff r).mpr
  intro w h u ux uy
  obtain ⟨e,g⟩ := (bondIff r w).mp h
  have p := bilateral r uy ux e g
  exact ⟨p.1.symm,p.2.symm⟩

/-- The case of a tester equal to the last modal coordinate is the
    only one that requires a new name. -/
theorem supportDia {x y i e : A} (ix : i ≠ x) (iy : i ≠ y) (gi : Good i)
    (h : support P x y e) : support P x y (dia i e) := by
  apply (supportIff r).mpr
  intro v hv u ux uy
  by_cases ui : u = i
  · subst u
    obtain ⟨z,zx,zy,zi,_,ez⟩ := pad r (dia i e) x y i i
    obtain ⟨t,rt,et⟩ := copy r i z v
    have zv := (ez v).mpr hv
    have zt := self r rt zv
    obtain ⟨s,rs,es⟩ := (diaEval r t i e).mp ((ez t).mp zt)
    obtain ⟨xz,yz⟩ := (supportIff r).mp h s es z zx zy
    have ax := bilateral r ix.symm zx.symm et (good r gi t)
    have ay := bilateral r iy.symm zy.symm et (good r gi t)
    have l := (vm r ix zi.symm rs gi).trans (xz.trans (vm r iy zi.symm rs gi).symm)
    have d := (vm r zi.symm ix rs gi).trans (yz.trans (vm r zi.symm iy rs gi).symm)
    exact ⟨(active r zx zi rt zv).trans (ax.2.trans
      (l.trans (ay.2.symm.trans (active r zy zi rt zv).symm))),
      (active r zi zx rt zv).trans (ax.1.trans
      (d.trans (ay.1.symm.trans (active r zi zy rt zv).symm)))⟩
  obtain ⟨w,rw,ew⟩ := (diaEval r v i e).mp hv
  obtain ⟨l,d⟩ := (supportIff r).mp h w ew u ux uy
  exact ⟨(vm r ix (Ne.symm ui) rw gi).trans (l.trans (vm r iy (Ne.symm ui) rw gi).symm),
         (vm r (Ne.symm ui) ix rw gi).trans (d.trans (vm r (Ne.symm ui) iy rw gi).symm)⟩

theorem copyStep {x y u : A} {w v : World P} (ux : u ≠ x) (uy : u ≠ y)
    (gx : Good x) (gu : Good u) (e : cp x y w) (t : rel u w v) :
    (inc x u v ↔ inc y u v) ∧ (inc u x v ↔ inc u y v) := by
  have h := supportDia r ux uy gu (supportCopy r x y)
  have b : w.has (bond x y) := (bondIff r w).mpr ⟨e,good r gx w⟩
  exact (supportIff r).mp h v ((diaEval r v u _).mpr ⟨w,relSymm r t,b⟩) u ux uy

#print axioms copyStep
#print axioms supportDia
#print axioms defSupport
end Mid
