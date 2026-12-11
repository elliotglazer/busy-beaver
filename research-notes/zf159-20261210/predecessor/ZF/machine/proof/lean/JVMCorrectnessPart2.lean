/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JVMCorrectnessBase

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem jrecordSites_chunk_2 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 128 64 = true := by decide +kernel

theorem jrecordSites_chunk_10 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 640 64 = true := by decide +kernel

theorem jrecordSites_chunk_18 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1152 64 = true := by decide +kernel

theorem jrecordSites_chunk_26 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1664 64 = true := by decide +kernel

theorem jrecordSites_chunk_34 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 2176 64 = true := by decide +kernel

theorem jrecordBypass_chunk_2 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 512 256 = true := by decide +kernel

theorem jrecordBypass_chunk_10 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 2560 66 = true := by decide +kernel

theorem jrecordPermProg_chunk_2 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      512 256 = true := by decide +kernel

theorem jrecordPermProg_chunk_10 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      2560 66 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
