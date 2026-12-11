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

theorem jrecordSites_chunk_3 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 192 64 = true := by decide +kernel

theorem jrecordSites_chunk_11 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 704 64 = true := by decide +kernel

theorem jrecordSites_chunk_19 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1216 64 = true := by decide +kernel

theorem jrecordSites_chunk_27 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1728 64 = true := by decide +kernel

theorem jrecordSites_chunk_35 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 2240 64 = true := by decide +kernel

theorem jrecordBypass_chunk_3 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 768 256 = true := by decide +kernel

theorem jrecordPermProg_chunk_3 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      768 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
