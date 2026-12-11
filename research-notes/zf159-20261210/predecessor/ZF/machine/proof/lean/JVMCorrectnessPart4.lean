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

theorem jrecordSites_chunk_4 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 256 64 = true := by decide +kernel

theorem jrecordSites_chunk_12 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 768 64 = true := by decide +kernel

theorem jrecordSites_chunk_20 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1280 64 = true := by decide +kernel

theorem jrecordSites_chunk_28 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1792 64 = true := by decide +kernel

theorem jrecordSites_chunk_36 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 2304 64 = true := by decide +kernel

theorem jrecordBypass_chunk_4 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 1024 256 = true := by decide +kernel

theorem jrecordPermProg_chunk_4 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      1024 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
