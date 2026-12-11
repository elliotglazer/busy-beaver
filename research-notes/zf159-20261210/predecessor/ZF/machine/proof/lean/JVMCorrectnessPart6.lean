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

theorem jrecordSites_chunk_6 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 384 64 = true := by decide +kernel

theorem jrecordSites_chunk_14 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 896 64 = true := by decide +kernel

theorem jrecordSites_chunk_22 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1408 64 = true := by decide +kernel

theorem jrecordSites_chunk_30 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1920 64 = true := by decide +kernel

theorem jrecordSites_chunk_38 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 2432 64 = true := by decide +kernel

theorem jrecordBypass_chunk_6 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 1536 256 = true := by decide +kernel

theorem jrecordPermProg_chunk_6 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      1536 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
