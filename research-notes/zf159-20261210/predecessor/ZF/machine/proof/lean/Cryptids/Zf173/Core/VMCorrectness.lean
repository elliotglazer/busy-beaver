/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectnessBase
public import Cryptids.Zf173.Core.VMCorrectnessPart0
public import Cryptids.Zf173.Core.VMCorrectnessPart1
public import Cryptids.Zf173.Core.VMCorrectnessPart2
public import Cryptids.Zf173.Core.VMCorrectnessPart3
public import Cryptids.Zf173.Core.VMCorrectnessPart4
public import Cryptids.Zf173.Core.VMCorrectnessPart5
public import Cryptids.Zf173.Core.VMCorrectnessPart6
public import Cryptids.Zf173.Core.VMCorrectnessPart7

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm
open ZfcIndependentTm.Bootloader

theorem recordSites_valid (pc : Fin ghostLen) :
    recordHW.checkLiveSite recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive pc = true := by
  have _hlt : pc.val < 2628 := pc.isLt
  by_cases pc.val < 1344
  · by_cases pc.val < 640
    · by_cases pc.val < 320
      · by_cases pc.val < 128
        · by_cases pc.val < 64
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_0 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_1 pc (by omega)
              (by omega)
        · by_cases pc.val < 192
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_2 pc (by omega)
              (by omega)
          · by_cases pc.val < 256
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_3 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_4 pc (by omega)
                (by omega)
      · by_cases pc.val < 448
        · by_cases pc.val < 384
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_5 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_6 pc (by omega)
              (by omega)
        · by_cases pc.val < 512
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_7 pc (by omega)
              (by omega)
          · by_cases pc.val < 576
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_8 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_9 pc (by omega)
                (by omega)
    · by_cases pc.val < 960
      · by_cases pc.val < 768
        · by_cases pc.val < 704
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_10 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_11 pc (by omega)
              (by omega)
        · by_cases pc.val < 832
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_12 pc (by omega)
              (by omega)
          · by_cases pc.val < 896
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_13 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_14 pc (by omega)
                (by omega)
      · by_cases pc.val < 1152
        · by_cases pc.val < 1024
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_15 pc (by omega)
              (by omega)
          · by_cases pc.val < 1088
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_16 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_17 pc (by omega)
                (by omega)
        · by_cases pc.val < 1216
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_18 pc (by omega)
              (by omega)
          · by_cases pc.val < 1280
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_19 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_20 pc (by omega)
                (by omega)
  · by_cases pc.val < 1984
    · by_cases pc.val < 1664
      · by_cases pc.val < 1472
        · by_cases pc.val < 1408
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_21 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_22 pc (by omega)
              (by omega)
        · by_cases pc.val < 1536
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_23 pc (by omega)
              (by omega)
          · by_cases pc.val < 1600
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_24 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_25 pc (by omega)
                (by omega)
      · by_cases pc.val < 1792
        · by_cases pc.val < 1728
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_26 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_27 pc (by omega)
              (by omega)
        · by_cases pc.val < 1856
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_28 pc (by omega)
              (by omega)
          · by_cases pc.val < 1920
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_29 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_30 pc (by omega)
                (by omega)
    · by_cases pc.val < 2304
      · by_cases pc.val < 2112
        · by_cases pc.val < 2048
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_31 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_32 pc (by omega)
              (by omega)
        · by_cases pc.val < 2176
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_33 pc (by omega)
              (by omega)
          · by_cases pc.val < 2240
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_34 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_35 pc (by omega)
                (by omega)
      · by_cases pc.val < 2496
        · by_cases pc.val < 2368
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_36 pc (by omega)
              (by omega)
          · by_cases pc.val < 2432
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_37 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_38 pc (by omega)
                (by omega)
        · by_cases pc.val < 2560
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_39 pc (by omega)
              (by omega)
          · by_cases pc.val < 2624
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_40 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_41 pc (by omega)
                (by omega)

theorem recordBypass_valid (pc : Fin recordProgLen) :
    isBypassStep recordProg recordInlineProg pc = true := by
  have _hlt : pc.val < 2626 := pc.isLt
  by_cases pc.val < 1280
  · by_cases pc.val < 512
    · by_cases pc.val < 256
      · exact checkFinRange_sound recordBypass_chunk_0 pc (by omega) (by omega)
      · exact checkFinRange_sound recordBypass_chunk_1 pc (by omega) (by omega)
    · by_cases pc.val < 768
      · exact checkFinRange_sound recordBypass_chunk_2 pc (by omega) (by omega)
      · by_cases pc.val < 1024
        · exact checkFinRange_sound recordBypass_chunk_3 pc (by omega) (by omega)
        · exact checkFinRange_sound recordBypass_chunk_4 pc (by omega) (by omega)
  · by_cases pc.val < 2048
    · by_cases pc.val < 1536
      · exact checkFinRange_sound recordBypass_chunk_5 pc (by omega) (by omega)
      · by_cases pc.val < 1792
        · exact checkFinRange_sound recordBypass_chunk_6 pc (by omega) (by omega)
        · exact checkFinRange_sound recordBypass_chunk_7 pc (by omega) (by omega)
    · by_cases pc.val < 2304
      · exact checkFinRange_sound recordBypass_chunk_8 pc (by omega) (by omega)
      · by_cases pc.val < 2560
        · exact checkFinRange_sound recordBypass_chunk_9 pc (by omega) (by omega)
        · exact checkFinRange_sound recordBypass_chunk_10 pc (by omega) (by omega)

theorem recordPermProg_eq (pc : Fin recordProgLen) :
    recordProg pc = mapRMInstr recordPhysReg (recordLogicalProg pc) := by
  have h : (recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc)) = true := by
    have _hlt : pc.val < 2626 := pc.isLt
    by_cases pc.val < 1280
    · by_cases pc.val < 512
      · by_cases pc.val < 256
        · exact checkFinRange_sound recordPermProg_chunk_0 pc (by omega) (by omega)
        · exact checkFinRange_sound recordPermProg_chunk_1 pc (by omega) (by omega)
      · by_cases pc.val < 768
        · exact checkFinRange_sound recordPermProg_chunk_2 pc (by omega) (by omega)
        · by_cases pc.val < 1024
          · exact checkFinRange_sound recordPermProg_chunk_3 pc (by omega) (by omega)
          · exact checkFinRange_sound recordPermProg_chunk_4 pc (by omega) (by omega)
    · by_cases pc.val < 2048
      · by_cases pc.val < 1536
        · exact checkFinRange_sound recordPermProg_chunk_5 pc (by omega) (by omega)
        · by_cases pc.val < 1792
          · exact checkFinRange_sound recordPermProg_chunk_6 pc (by omega) (by omega)
          · exact checkFinRange_sound recordPermProg_chunk_7 pc (by omega) (by omega)
      · by_cases pc.val < 2304
        · exact checkFinRange_sound recordPermProg_chunk_8 pc (by omega) (by omega)
        · by_cases pc.val < 2560
          · exact checkFinRange_sound recordPermProg_chunk_9 pc (by omega) (by omega)
          · exact checkFinRange_sound recordPermProg_chunk_10 pc (by omega) (by omega)
  exact beq_iff_eq.mp h

theorem ghostClosed (p : Fin recordProgLen) : ghostClose p = true := by
  have h : p.val < 2626 := p.isLt
  by_cases h0 : p.val < 256
  · exact checkFinRange_sound ghostClose_0 p (by omega) (by omega)
  by_cases h1 : p.val < 512
  · exact checkFinRange_sound ghostClose_1 p (by omega) (by omega)
  by_cases h2 : p.val < 768
  · exact checkFinRange_sound ghostClose_2 p (by omega) (by omega)
  by_cases h3 : p.val < 1024
  · exact checkFinRange_sound ghostClose_3 p (by omega) (by omega)
  by_cases h4 : p.val < 1280
  · exact checkFinRange_sound ghostClose_4 p (by omega) (by omega)
  by_cases h5 : p.val < 1536
  · exact checkFinRange_sound ghostClose_5 p (by omega) (by omega)
  by_cases h6 : p.val < 1792
  · exact checkFinRange_sound ghostClose_6 p (by omega) (by omega)
  by_cases h7 : p.val < 2048
  · exact checkFinRange_sound ghostClose_7 p (by omega) (by omega)
  by_cases h8 : p.val < 2304
  · exact checkFinRange_sound ghostClose_8 p (by omega) (by omega)
  by_cases h9 : p.val < 2560
  · exact checkFinRange_sound ghostClose_9 p (by omega) (by omega)
  exact checkFinRange_sound ghostClose_10 p (by omega) (by omega)

def ghostGood (s : RMState recordNumRegs recordProgLen) : Prop :=
  ∀ i ∈ ghostG s.pc, s.regs i = 0

theorem ghostNext {s t : RMState recordNumRegs recordProgLen} (hs : ghostGood s)
    (h : rmStep recordInlineProg s = some t) : ghostGood t := by
  have hc := ghostClosed s.pc
  unfold ghostClose at hc
  unfold rmStep at h
  cases he : recordInlineProg s.pc with
  | halt => simp [he] at h
  | jmp n =>
    simp only [he, Option.some.injEq] at h
    simp only [he, List.all_eq_true, ghostMem_true] at hc
    subst t
    exact fun i hi => hs i (hc i hi)
  | inc r n =>
    simp only [he, Option.some.injEq] at h
    simp only [he, List.all_eq_true, decide_eq_true_eq, ghostMem_true, Bool.and_eq_true] at hc
    subst t
    intro i hi
    obtain ⟨hne, hmem⟩ := hc i hi
    simpa only [updateReg, ite_eq_right hne] using hs i hmem
  | decNZ r a b =>
    simp only [he, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.or_eq_true, ghostMem_true] at hc
    cases hr : s.regs r with
    | zero =>
      simp only [he, hr, Option.some.injEq] at h
      subst t
      intro i hi
      rcases hc.1 i hi with rfl | hi'
      · exact hr
      · exact hs i hi'
    | succ v =>
      simp only [he, hr, Option.some.injEq] at h
      subst t
      intro i hi
      obtain ⟨hne, hmem⟩ := hc.2 i hi
      simpa only [updateReg, ite_eq_right hne] using hs i hmem

theorem ghostOrdinary (s : RMState recordNumRegs recordProgLen) (hp : s.pc.val ≠ 22) :
    rmStep ghostProg (ghostLift s) = (rmStep recordInlineProg s).map ghostLift := by
  unfold rmStep
  simp only [ghostLift, ghost_other hp]
  cases he : recordInlineProg s.pc with
  | decNZ k z n => simp only [ghostInstr]; cases s.regs k <;> rfl
  | _ => rfl

theorem ghostStop {s : RMState recordNumRegs recordProgLen}
    (h : rmStep recordInlineProg s = none) :
    rmStep ghostProg (ghostLift s) = none := by
  have hp : s.pc.val ≠ 22 := by
    intro hpc
    have he : s.pc = 22 := Fin.ext hpc
    simp [rmStep, he, old_22] at h
  rw [ghostOrdinary s hp, h]
  rfl

theorem ghostStep {s t : RMState recordNumRegs recordProgLen} (hg : ghostGood s)
    (h : rmStep recordInlineProg s = some t) :
    rmStep ghostProg (ghostLift s) = some (ghostLift t) ∨
    ∃ u, rmStep ghostProg (ghostLift s) = some u ∧
      rmStep ghostProg u = some (ghostLift t) := by
  by_cases hp : s.pc.val = 22
  · have he : s.pc = 22 := Fin.ext hp
    have hy : s.regs 1 = 0 := hg 1 (by rw [he, ghostG_22]; simp)
    have hz : s.regs 8 = 0 := hg 8 (by rw [he, ghostG_22]; simp)
    simp only [rmStep, he, old_22, Option.some.injEq] at h
    subst t
    refine Or.inr ⟨⟨27, s.regs⟩, ?_, ?_⟩
    · have hp' : (ghostLift s).pc = 22 := Fin.ext hp
      simp only [rmStep, hp', ghost_22]
      change (match s.regs 1 with
        | 0 => some (RMState.mk (27 : Fin ghostLen) s.regs)
        | n+1 => some ⟨2626, updateReg s.regs 1 n⟩) = _
      rw [hy]
    · simp only [rmStep, ghost_27, hz]
      rfl
  · left
    rw [ghostOrdinary s hp, h]
    rfl

theorem ghostForward {s : RMState recordNumRegs recordProgLen}
    (h : RMHalts recordInlineProg s) (hg : ghostGood s) :
    RMHalts ghostProg (ghostLift s) := by
  induction h with
  | halt hh => exact .halt (ghostStop hh)
  | step hh _ ih =>
    have ht := ih (ghostNext hg hh)
    rcases ghostStep hg hh with hx | ⟨u, hx, hy⟩
    · exact .step hx ht
    · exact .step hx (.step hy ht)

theorem ghostBackward {u : RMState recordNumRegs ghostLen} (h : RMHalts ghostProg u) :
    (∀ s, ghostGood s → u = ghostLift s → RMHalts recordInlineProg s) ∧
    (∀ s, ghostGood s → rmStep ghostProg u = some (ghostLift s) → RMHalts recordInlineProg s) := by
  induction h with
  | halt hh =>
    constructor
    · rintro s hs rfl
      cases he : rmStep recordInlineProg s with
      | none => exact .halt he
      | some t =>
        rcases ghostStep hs he with hx | ⟨_, hx, _⟩ <;> cases (hh.symm.trans hx)
    · intro s _ he
      cases (hh.symm.trans he)
  | step hh _ ih =>
    constructor
    · rintro s hs rfl
      cases he : rmStep recordInlineProg s with
      | none => exact .halt he
      | some t =>
        apply TM.Terminates.step he
        have ht := ghostNext hs he
        rcases ghostStep hs he with hx | ⟨v, hx, hy⟩
        · exact ih.1 t ht (Option.some.inj (hh.symm.trans hx))
        · rw [hh] at hx
          cases Option.some.inj hx
          exact ih.2 t ht hy
    · intro s hs he
      exact ih.1 s hs (Option.some.inj (hh.symm.trans he))

theorem ghostHalts : RMHalts recordInlineProg recordBootPhysState ↔
    RMHalts ghostProg (ghostLift recordBootPhysState) := by
  have hg : ghostGood recordBootPhysState := by simp [ghostGood, ghostG_init]
  exact ⟨fun h => ghostForward h hg, fun h => (ghostBackward h).1 _ hg rfl⟩

theorem ghostBoot_frame :
    recordBootedZConfig.toConfig =
      (recordHW.frameZConfig ghostPath recordBase recordInitRho (ghostLift recordBootPhysState).pc
        recordBootPhysState.regs recordInitPad).toConfig :=
  recordBoot_frame

theorem recordMachine_halts_iff :
    recordMachine.Halts ↔ RMHalts recordLogicalProg recordCanonicalState := by
  have hboot : recordMachine.Reaches Config.init
      (recordHW.frameZConfig ghostPath recordBase recordInitRho (ghostLift recordBootPhysState).pc
        recordBootPhysState.regs recordInitPad).toConfig := by
    rw [← ghostBoot_frame]
    exact recordMachine_boot
  have htm :
      recordMachine.Halts ↔ RMHalts ghostProg (ghostLift recordBootPhysState) := by
    rw [TM.halts_iff_haltsFrom_of_reaches hboot]
    exact LeftShiftArithHW.haltsFrom_iff_terminates_live recordMachine recordHW
      recordWindowFuel ghostProg ghostPath ghostLive recordBase recordInitRho
      recordHW_valid recordSites_valid (ghostLift recordBootPhysState) rfl recordInitPad
  have hbp : RMHalts recordProg recordBootPhysState ↔
    RMHalts recordInlineProg recordBootPhysState :=
    rmHalts_bypass_iff recordProg recordInlineProg recordBypass_valid recordBootPhysState
  have hperm : RMHalts recordProg recordBootPhysState ↔
    RMHalts recordLogicalProg recordBootLogicalState := by
    rw [rmHalts_congr_prog recordProg (fun pc => mapRMInstr recordPhysReg (recordLogicalProg pc))
      recordPermProg_eq]
    exact rmHalts_perm_iff recordPhysReg recordInvPhysReg recordPerm_inv1 recordPerm_inv2
      recordLogicalProg recordBootLogicalState
  exact (htm.trans ghostHalts.symm).trans (hbp.symm.trans (hperm.trans recordBoot_to_canonical))

end ZfcIndependentTm.VMCorrectness
