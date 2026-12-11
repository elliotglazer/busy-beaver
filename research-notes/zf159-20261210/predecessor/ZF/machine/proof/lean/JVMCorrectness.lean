/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JVMCorrectnessBase
public import JVMCorrectnessPart0
public import JVMCorrectnessPart1
public import JVMCorrectnessPart2
public import JVMCorrectnessPart3
public import JVMCorrectnessPart4
public import JVMCorrectnessPart5
public import JVMCorrectnessPart6
public import JVMCorrectnessPart7

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm
open ZfcIndependentTm.Bootloader

theorem jrecordSites_valid (pc : Fin jghostLen) :
    jrecordHW.checkLiveSite jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive pc = true := by
  have _hlt : pc.val < 2496 := pc.isLt
  by_cases pc.val < 1344
  · by_cases pc.val < 640
    · by_cases pc.val < 320
      · by_cases pc.val < 128
        · by_cases pc.val < 64
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_0 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_1 pc (by omega)
              (by omega)
        · by_cases pc.val < 192
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_2 pc (by omega)
              (by omega)
          · by_cases pc.val < 256
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_3 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_4 pc (by omega)
                (by omega)
      · by_cases pc.val < 448
        · by_cases pc.val < 384
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_5 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_6 pc (by omega)
              (by omega)
        · by_cases pc.val < 512
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_7 pc (by omega)
              (by omega)
          · by_cases pc.val < 576
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_8 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_9 pc (by omega)
                (by omega)
    · by_cases pc.val < 960
      · by_cases pc.val < 768
        · by_cases pc.val < 704
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_10 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_11 pc (by omega)
              (by omega)
        · by_cases pc.val < 832
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_12 pc (by omega)
              (by omega)
          · by_cases pc.val < 896
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_13 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_14 pc (by omega)
                (by omega)
      · by_cases pc.val < 1152
        · by_cases pc.val < 1024
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_15 pc (by omega)
              (by omega)
          · by_cases pc.val < 1088
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_16 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_17 pc (by omega)
                (by omega)
        · by_cases pc.val < 1216
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_18 pc (by omega)
              (by omega)
          · by_cases pc.val < 1280
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_19 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_20 pc (by omega)
                (by omega)
  · by_cases pc.val < 1984
    · by_cases pc.val < 1664
      · by_cases pc.val < 1472
        · by_cases pc.val < 1408
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_21 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_22 pc (by omega)
              (by omega)
        · by_cases pc.val < 1536
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_23 pc (by omega)
              (by omega)
          · by_cases pc.val < 1600
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_24 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_25 pc (by omega)
                (by omega)
      · by_cases pc.val < 1792
        · by_cases pc.val < 1728
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_26 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_27 pc (by omega)
              (by omega)
        · by_cases pc.val < 1856
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_28 pc (by omega)
              (by omega)
          · by_cases pc.val < 1920
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_29 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_30 pc (by omega)
                (by omega)
    · by_cases pc.val < 2304
      · by_cases pc.val < 2112
        · by_cases pc.val < 2048
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_31 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_32 pc (by omega)
              (by omega)
        · by_cases pc.val < 2176
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_33 pc (by omega)
              (by omega)
          · by_cases pc.val < 2240
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_34 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_35 pc (by omega)
                (by omega)
      · by_cases pc.val < 2496
        · by_cases pc.val < 2368
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_36 pc (by omega)
              (by omega)
          · by_cases pc.val < 2432
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_37 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_38 pc (by omega)
                (by omega)
        · by_cases pc.val < 2560
          · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_39 pc (by omega)
              (by omega)
          · by_cases pc.val < 2624
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_40 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound jrecordSites_chunk_41 pc (by omega)
                (by omega)

theorem jrecordBypass_valid (pc : Fin jrecordProgLen) :
    isBypassStep jrecordProg jrecordInlineProg pc = true := by
  have _hlt : pc.val < 2494 := pc.isLt
  by_cases pc.val < 1280
  · by_cases pc.val < 512
    · by_cases pc.val < 256
      · exact checkFinRange_sound jrecordBypass_chunk_0 pc (by omega) (by omega)
      · exact checkFinRange_sound jrecordBypass_chunk_1 pc (by omega) (by omega)
    · by_cases pc.val < 768
      · exact checkFinRange_sound jrecordBypass_chunk_2 pc (by omega) (by omega)
      · by_cases pc.val < 1024
        · exact checkFinRange_sound jrecordBypass_chunk_3 pc (by omega) (by omega)
        · exact checkFinRange_sound jrecordBypass_chunk_4 pc (by omega) (by omega)
  · by_cases pc.val < 2048
    · by_cases pc.val < 1536
      · exact checkFinRange_sound jrecordBypass_chunk_5 pc (by omega) (by omega)
      · by_cases pc.val < 1792
        · exact checkFinRange_sound jrecordBypass_chunk_6 pc (by omega) (by omega)
        · exact checkFinRange_sound jrecordBypass_chunk_7 pc (by omega) (by omega)
    · by_cases pc.val < 2304
      · exact checkFinRange_sound jrecordBypass_chunk_8 pc (by omega) (by omega)
      · by_cases pc.val < 2560
        · exact checkFinRange_sound jrecordBypass_chunk_9 pc (by omega) (by omega)
        · exact checkFinRange_sound jrecordBypass_chunk_10 pc (by omega) (by omega)

theorem jrecordPermProg_eq (pc : Fin jrecordProgLen) :
    jrecordProg pc = mapRMInstr jrecordPhysReg (jrecordLogicalProg pc) := by
  have h : (jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc)) = true := by
    have _hlt : pc.val < 2494 := pc.isLt
    by_cases pc.val < 1280
    · by_cases pc.val < 512
      · by_cases pc.val < 256
        · exact checkFinRange_sound jrecordPermProg_chunk_0 pc (by omega) (by omega)
        · exact checkFinRange_sound jrecordPermProg_chunk_1 pc (by omega) (by omega)
      · by_cases pc.val < 768
        · exact checkFinRange_sound jrecordPermProg_chunk_2 pc (by omega) (by omega)
        · by_cases pc.val < 1024
          · exact checkFinRange_sound jrecordPermProg_chunk_3 pc (by omega) (by omega)
          · exact checkFinRange_sound jrecordPermProg_chunk_4 pc (by omega) (by omega)
    · by_cases pc.val < 2048
      · by_cases pc.val < 1536
        · exact checkFinRange_sound jrecordPermProg_chunk_5 pc (by omega) (by omega)
        · by_cases pc.val < 1792
          · exact checkFinRange_sound jrecordPermProg_chunk_6 pc (by omega) (by omega)
          · exact checkFinRange_sound jrecordPermProg_chunk_7 pc (by omega) (by omega)
      · by_cases pc.val < 2304
        · exact checkFinRange_sound jrecordPermProg_chunk_8 pc (by omega) (by omega)
        · by_cases pc.val < 2560
          · exact checkFinRange_sound jrecordPermProg_chunk_9 pc (by omega) (by omega)
          · exact checkFinRange_sound jrecordPermProg_chunk_10 pc (by omega) (by omega)
  exact beq_iff_eq.mp h


/-- The new literal's raw startup and all its physical windows suffice to
    characterize halting for arbitrary unbounded unary values. -/
theorem jrecordMachine_halts_iff_physical :
    jrecordMachine.Halts ↔ RMHalts jghostProg ⟨18, jrecordBootPhysState.regs⟩ := by
  have hboot : jrecordMachine.Reaches Config.init
      (jrecordHW.frameZConfig jghostPath jrecordBase jrecordInitRho (18 : Fin jghostLen)
        jrecordBootPhysState.regs jrecordInitPad).toConfig := by
    rw [← jghostBoot_frame_direct]
    exact jrecordMachine_boot
  rw [TM.halts_iff_haltsFrom_of_reaches hboot]
  exact LeftShiftArithHW.haltsFrom_iff_terminates_live jrecordMachine jrecordHW
    jrecordWindowFuel jghostProg jghostPath jghostLive jrecordBase jrecordInitRho
    jrecordHW_valid jrecordSites_valid ⟨18, jrecordBootPhysState.regs⟩ rfl jrecordInitPad

end ZfcIndependentTm.VMCorrectness
