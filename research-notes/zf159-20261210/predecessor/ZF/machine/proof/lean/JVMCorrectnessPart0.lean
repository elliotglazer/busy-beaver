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

theorem jrecordSites_chunk_0 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 0 64 = true := by decide +kernel

theorem jrecordSites_chunk_8 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 512 64 = true := by decide +kernel

theorem jrecordSites_chunk_16 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1024 64 = true := by decide +kernel

theorem jrecordSites_chunk_24 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 1536 64 = true := by decide +kernel

theorem jrecordSites_chunk_32 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 2048 64 = true := by decide +kernel

theorem jrecordSites_chunk_40 :
    jrecordHW.checkLiveSiteRange jrecordMachine jrecordWindowFuel jghostProg jghostPath
      jghostLive 2560 64 = true := by decide +kernel

theorem jrecordBypass_chunk_0 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 0 256 = true := by decide +kernel

theorem jrecordBypass_chunk_8 :
    checkFinRange (isBypassStep jrecordProg jrecordInlineProg) 2048 256 = true := by decide +kernel

theorem jrecordPermProg_chunk_0 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      0 256 = true := by decide +kernel

theorem jrecordPermProg_chunk_8 :
    checkFinRange (fun pc => jrecordProg pc == mapRMInstr jrecordPhysReg (jrecordLogicalProg pc))
      2048 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
