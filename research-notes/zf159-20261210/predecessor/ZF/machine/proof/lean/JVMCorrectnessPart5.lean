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

theorem jrecordSites_chunk_5 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 320 64 = true := by decide +kernel

theorem jrecordSites_chunk_13 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 832 64 = true := by decide +kernel

theorem jrecordSites_chunk_21 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1344 64 = true := by decide +kernel

theorem jrecordSites_chunk_29 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1856 64 = true := by decide +kernel

theorem jrecordSites_chunk_37 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 2368 64 = true := by decide +kernel

theorem jrecordBypass_chunk_5 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 1280 256 = true := by decide +kernel

theorem jrecordPermProg_chunk_5 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      1280 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
