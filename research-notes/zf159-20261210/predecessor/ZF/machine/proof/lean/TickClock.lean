/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Parts of tickStepBound adapted from JCProofArith.lean,
Copyright (c) 2026 Google LLC. Released under Apache 2.0 license.
-/
import TickExec
import TickCover

open FirstOrder FirstOrder.Language
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open Tick166
namespace ZfcIndependentTm.Sigma1.J168
noncomputable section

section Generic
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem tickDecodeBound (code : A) :
    leA A (cDecodeStepA A code).2 (sndC A code) := by
  unfold cDecodeStepA
  dsimp only
  split_ifs
  · exact pa_le_refl hPA _
  · exact pa_sndC_le hPA _
  · exact pa_le_trans hPA (pa_sndC_le hPA _) (pa_sndC_le hPA _)

theorem tickStepBound {code pl' : A} {m m' : CMemA A}
    (h : cStepPlA A code m = some (pl', m')) : leA A pl' (sndC A code) := by
  unfold cStepPlA at h
  dsimp only at h
  cases hd : (cDecodeStepA A code).1 with
  | shift =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmdA A .shift m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact tickDecodeBound hPA code
  | mp x =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmdA A (.mp x) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact tickDecodeBound hPA code
  | ax a x y =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmdA A (.ax a x y) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h
      by_cases had : a = addA A m.d x
      · rw [ite_eq_left had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact pa_le_trans hPA (pa_sndC_le hPA _) (tickDecodeBound hPA code)
      · rw [ite_eq_right had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩; exact tickDecodeBound hPA code

theorem tickShift {t u : A} {m m' : CMemA A}
    (h : cStepPlA A (cWordShiftA A t) m = some (u,m')) : u = t := by
  unfold cStepPlA at h
  rw [pa_cDecodeStepA_wordShift hPA] at h
  dsimp only at h
  cases hx : cStepCmdA A .shift m with
  | none => rw [hx] at h; cases h
  | some _ => rw [hx] at h; cases h; rfl

theorem tickMp {t u x : A} {m m' : CMemA A}
    (h : cStepPlA A (cWordMpA A x t) m = some (u,m')) : u = t := by
  unfold cStepPlA at h
  rw [pa_cDecodeStepA_wordMp hPA] at h
  dsimp only at h
  cases hx : cStepCmdA A (.mp x) m with
  | none => rw [hx] at h; cases h
  | some _ => rw [hx] at h; cases h; rfl

theorem tickAx {t u k x y : A} {m m' : CMemA A}
    (h : cStepPlA A (cWordAxA A k x y t) m = some (u,m'))
    (hne : k ≠ addA A m.d x) : u = t := by
  unfold cStepPlA at h
  rw [pa_cDecodeStepA_wordAx hPA] at h
  dsimp only at h
  cases hx : cStepCmdA A (.ax k x y) m with
  | none => rw [hx] at h; cases h
  | some _ => rw [hx] at h; dsimp only at h; rw [ite_eq_right hne] at h; cases h; rfl

end Generic
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M

theorem tickDrainBound {x u : A} {m m' : CMemA A}
    (h : cStepPlA A x m = some (u,m')) : B u ≤ x+1 := by
  have hPA := pam_models_PA (M := M)
  have hu : u ≤ sndC A x := tickStepBound hPA h
  have hb : B u ≤ B (sndC A x) := by
    by_contra hn
    have e := le_antisymm hu (Breflect (le_of_not_ge hn))
    rw [e] at hn
    exact hn le_rfl
  refine hb.trans ?_
  have hp : mPair (sndC A x) (fstC A x) = x :=
    (cPairA_pam_eq _ _).symm.trans (pa_pairC_unpairC hPA _)
  exact (Bupper _ _).trans (le_of_eq (congrArg (· + 1) hp))

theorem tickClock (hn : ¬ ArithCEnumHalts A) : Clock (Bad (M := M)) := by
  have hPA := pam_models_PA (M := M)
  refine ⟨defBad,badSeed,?_,?_,?_,?_,?_⟩
  · intro c hb
    have hs := badStep hn hb
    simp only [zeroA_pam, ite_true] at hs
    obtain ⟨u,m,m',he,hb'⟩ := hs
    have h : u = c := tickShift hPA he
    exact h ▸ hb'
  · intro c w pos hb
    rcases eq_zero_or_exists_succ w with rfl | ⟨x,rfl⟩
    · exact False.elim (lt_irrefl _ pos)
    obtain ⟨u,m,m',he,hb'⟩ := badPos hn hb
    exact ⟨u,tickDrainBound he,hb'⟩
  · intro c t hb
    have e : B t = cWordShiftA A t + 1 := by
      rw [B,cWordShiftA,pairC,cPairA_pam_eq,zeroA_pam]
    rw [e] at hb
    obtain ⟨u,m,m',he,hb'⟩ := badPos hn hb
    exact (tickShift hPA he) ▸ hb'
  · intro c t hb
    have e : mPair (mPair t 0) 1 = cWordMpA A 0 t := by
      simp only [cWordMpA,pairC,cPairA_pam_eq,ofNatA_pam,Nat.cast_one]
    rw [e] at hb
    obtain ⟨u,m,m',he,hb'⟩ := badPos hn hb
    exact (tickMp hPA he) ▸ hb'
  · intro c z k hb
    have e : mPair (mPair (mPair z k) (k+1)) (k+2) = cWordAxA A k (k+1) k z := by
      simp only [cWordAxA,pairC,cPairA_pam_eq,ofNatA_pam,Nat.cast_ofNat,addA_pam]
    rw [e] at hb
    obtain ⟨u,m,m',he,hb'⟩ := badPos hn hb
    have hne : k ≠ addA A m.d (k+1) := ne_of_lt
      (show k+1 ≤ m.d + (k+1) from ⟨m.d,add_comm _ _⟩)
    exact (tickAx hPA he hne) ▸ hb'

theorem tickHaltsOfForcing {q : A} (ht : ∀ m : CMemA A, TailExecNone A q m) :
    ArithCEnumHalts A := by
  by_contra hn
  obtain ⟨c,hb⟩ := clockHits (tickClock hn) q
  exact hn (tickHaltsOfTail hb ht)

#print axioms tickClock
#print axioms tickHaltsOfForcing
end
end ZfcIndependentTm.Sigma1.J168
