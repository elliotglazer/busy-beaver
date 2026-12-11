module

public import JVMCorrectnessBase

@[expose] public section
namespace ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm
open ZfcIndependentTm.Bootloader

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem jrawOnlyHalt :
    ((List.finRange 161).flatMap fun q =>
      ([false, true].filter fun b => (jrecordMachine.trans q b).next.isNone).map
        (fun b => (q,b))) = [(108,false)] := by decide +kernel

theorem jrawNoEarlyHalt {n : ℕ} (hn : n ≤ 10156) :
    ¬ (jrecordMachine.steps n Config.init).IsHalted := by
  intro h
  have t := jrecordMachine.isHalted_steps_mono h hn
  rw [jrawStartupConfig] at t
  cases t

theorem jrawBootRegs :
    (List.finRange 9).map jrecordBootPhysState.regs = [4,0,2,6,0,0,0,0,0] := by
  decide +kernel

theorem jrawStartSite :
    jghostPath 18 = [true,false,false,false,false,false,false] ∧
      jghostProg 18 = .decNZ 0 20 19 := by decide +kernel

#print axioms jrawStartup
#print axioms jrecordMachine_boot
#print axioms jrawOnlyHalt
#print axioms jrawNoEarlyHalt
#print axioms jrawStartupFrame
#print axioms jrawBootRegs
#print axioms jrawStartSite
end ZfcIndependentTm.VMCorrectness
