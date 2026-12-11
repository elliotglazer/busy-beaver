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

theorem jrecordSites_chunk_1 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 64 64 = true := by decide +kernel

theorem jrecordSites_chunk_9 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 576 64 = true := by decide +kernel

theorem jrecordSites_chunk_17 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1088 64 = true := by decide +kernel

theorem jrecordSites_chunk_25 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1600 64 = true := by decide +kernel

theorem jrecordSites_chunk_33 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 2112 64 = true := by decide +kernel

theorem jrecordSites_chunk_41 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 2624 4 = true := by decide +kernel

theorem jrecordBypass_chunk_1 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 256 256 = true := by decide +kernel

theorem jrecordBypass_chunk_9 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 2304 256 = true := by decide +kernel

theorem jrecordPermProg_chunk_1 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      256 256 = true := by decide +kernel

theorem jrecordPermProg_chunk_9 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      2304 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
