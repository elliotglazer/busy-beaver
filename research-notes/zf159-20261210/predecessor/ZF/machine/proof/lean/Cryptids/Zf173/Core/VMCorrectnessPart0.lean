/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectnessBase

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

theorem recordSites_chunk_0 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 0 64 = true := by decide +kernel

theorem recordSites_chunk_8 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 512 64 = true := by decide +kernel

theorem recordSites_chunk_16 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 1024 64 = true := by decide +kernel

theorem recordSites_chunk_24 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 1536 64 = true := by decide +kernel

theorem recordSites_chunk_32 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 2048 64 = true := by decide +kernel

theorem recordSites_chunk_40 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 2560 64 = true := by decide +kernel

theorem recordBypass_chunk_0 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 0 256 = true := by decide +kernel

theorem recordBypass_chunk_8 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 2048 256 = true := by decide +kernel

theorem recordPermProg_chunk_0 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      0 256 = true := by decide +kernel

theorem recordPermProg_chunk_8 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      2048 256 = true := by decide +kernel


theorem ghostClose_0 : checkFinRange ghostClose 0 256 = true := by decide +kernel

theorem ghostClose_8 : checkFinRange ghostClose 2048 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
