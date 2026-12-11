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

theorem jrecordSites_chunk_7 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 448 64 = true := by decide +kernel

theorem jrecordSites_chunk_15 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 960 64 = true := by decide +kernel

theorem jrecordSites_chunk_23 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1472 64 = true := by decide +kernel

theorem jrecordSites_chunk_31 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1984 64 = true := by decide +kernel

theorem jrecordSites_chunk_39 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 2496 64 = true := by decide +kernel

theorem jrecordBypass_chunk_7 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 1792 256 = true := by decide +kernel

theorem jrecordPermProg_chunk_7 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      1792 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
