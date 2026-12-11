/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectnessBase

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

theorem recordSites_chunk_7 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 448 64 = true := by decide +kernel

theorem recordSites_chunk_15 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 960 64 = true := by decide +kernel

theorem recordSites_chunk_23 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 1472 64 = true := by decide +kernel

theorem recordSites_chunk_31 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 1984 64 = true := by decide +kernel

theorem recordSites_chunk_39 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel ghostProg ghostPath
      ghostLive 2496 64 = true := by decide +kernel

theorem recordBypass_chunk_7 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 1792 256 = true := by decide +kernel

theorem recordPermProg_chunk_7 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      1792 256 = true := by decide +kernel


theorem ghostClose_7 : checkFinRange ghostClose 1792 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
