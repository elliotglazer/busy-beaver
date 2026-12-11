/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectnessBase

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

theorem recordSites_chunk_5 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 320 64 = true := by decide +kernel

theorem recordSites_chunk_13 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 832 64 = true := by decide +kernel

theorem recordSites_chunk_21 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 1344 64 = true := by decide +kernel

theorem recordSites_chunk_29 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 1856 64 = true := by decide +kernel

theorem recordSites_chunk_37 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 2368 64 = true := by decide +kernel

theorem recordBypass_chunk_5 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 1280 256 = true := by decide +kernel

theorem recordPermProg_chunk_5 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      1280 256 = true := by decide +kernel


theorem ghostClose_5 : checkFinRange ghostClose 1280 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
