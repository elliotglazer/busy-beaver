/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectnessBase

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

theorem recordSites_chunk_1 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 64 64 = true := by decide +kernel

theorem recordSites_chunk_9 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 576 64 = true := by decide +kernel

theorem recordSites_chunk_17 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 1088 64 = true := by decide +kernel

theorem recordSites_chunk_25 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 1600 64 = true := by decide +kernel

theorem recordSites_chunk_33 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 2112 64 = true := by decide +kernel

theorem recordSites_chunk_41 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 2624 4 = true := by decide +kernel

theorem recordBypass_chunk_1 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 256 256 = true := by decide +kernel

theorem recordBypass_chunk_9 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 2304 256 = true := by decide +kernel

theorem recordPermProg_chunk_1 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      256 256 = true := by decide +kernel

theorem recordPermProg_chunk_9 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      2304 256 = true := by decide +kernel


theorem ghostClose_1 : checkFinRange ghostClose 256 256 = true := by decide +kernel

theorem ghostClose_9 : checkFinRange ghostClose 2304 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
