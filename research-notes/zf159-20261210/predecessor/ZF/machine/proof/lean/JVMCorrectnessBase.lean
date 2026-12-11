/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import JBootloader
public import JMachineDef
public import Cryptids.Zf173.Core.RMDefs
public import ZfThirdParty.FrameLayout
public import JRegisterProtocol
public import ZfThirdParty.Window
public import ZfThirdParty.Traversal
public import ZfThirdParty.Sites
public import ZfThirdParty.Tree
public import JTreeData
public import JGhostPhysical

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

section RecordInstanceBase

open ZfcIndependentTm.Bootloader

abbrev jrecordBase : ℤ := -8
def jrecordInitRho : List Bool := []
abbrev jrecordInitPad : ℕ := 11

def jrecordBootLogicalRegs : Fin jrecordNumRegs → ℕ :=
  fun r => [0, 2, 6, 0, 0, 0, 0, 0, 4].getD r.val 0
def jrecordBootPhysRegs : Fin jrecordNumRegs → ℕ :=
  fun r => jrecordBootLogicalRegs (jrecordInvPhysReg r)

def jrecordBootLogicalState : RMState jrecordNumRegs jrecordProgLen :=
  { pc := ⟨19, by decide⟩, regs := jrecordBootLogicalRegs }

def jrecordBootPhysState : RMState jrecordNumRegs jrecordProgLen :=
  { pc := ⟨19, by decide⟩, regs := jrecordBootPhysRegs }

def jrecordCanonicalState : RMState jrecordNumRegs jrecordProgLen := jrecordBootLogicalState

theorem jrecordHW_valid : jrecordHW.checkArithHW jrecordMachine = true := by decide +kernel

abbrev jrecordWindowFuel : ℕ := 169

theorem jrecordInitState_live : jrecordLive jrecordBootPhysState.pc = true := by decide +kernel


theorem jghostBoot_frame_direct :
    jrecordBootedZConfig.toConfig =
      (jrecordHW.frameZConfig jghostPath jrecordBase jrecordInitRho (18 : Fin jghostLen)
        jrecordBootPhysState.regs jrecordInitPad).toConfig :=
  (ZConfig.toConfig_eq_iff _ _).mpr (by decide +kernel)

theorem jrawStartupFrame :
    jrecordMachine.steps 10156 Config.init =
      (jrecordHW.frameZConfig jghostPath jrecordBase jrecordInitRho (18 : Fin jghostLen)
        jrecordBootPhysState.regs jrecordInitPad).toConfig :=
  jrawStartupConfig.trans jghostBoot_frame_direct

abbrev jrecordBootMergeSteps : ℕ := 0

theorem jrecordBoot_lift_segments {Q : RMState jrecordNumRegs jrecordProgLen → Prop}
    (_hstep : ∀ {k : ℕ} {s₁ s₂ : RMState jrecordNumRegs jrecordProgLen},
      ((rmSteps jrecordLogicalProg k s₁).map (rmStateEq · s₂)).getD false = true → Q s₂ → Q s₁)
    (hc : Q jrecordCanonicalState) :
    Q jrecordBootLogicalState :=
  hc

theorem jrecordBoot_to_canonical :
    RMHalts jrecordLogicalProg jrecordBootLogicalState ↔
      RMHalts jrecordLogicalProg jrecordCanonicalState := Iff.rfl

end RecordInstanceBase
end ZfcIndependentTm.VMCorrectness
