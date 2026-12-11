/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import Cryptids.Zf173.Core.Bootloader
public import Cryptids.Zf173.Core.MachineDef
public import Cryptids.Zf173.Core.RMDefs
public import ZfThirdParty.FrameLayout
public import ZfThirdParty.RegisterProtocol
public import ZfThirdParty.Window
public import ZfThirdParty.Traversal
public import ZfThirdParty.Sites
public import ZfThirdParty.Tree
public import ZfThirdParty.TreeData

/-!
# Concrete `zf_173` Bootstrap Instantiation & Re-Export Hub
(`Cryptids.Zf173.Core.VMCorrectnessBase`)

Re-exports Google's abstract register-machine layer (`Cryptids.Zf173.Core.RMDefs`) and the
7 MIT-adapted contextual DAG VM / `TreeData` / `recordHW` modules (`ZfThirdParty.*`, isolated
under `third_party/jamesyc_busybeaver/`), and defines the concrete blank-tape bootstrap
segments (`recordBoot_*`) connecting the all-blank tape to the canonical VM configuration.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

section RecordInstanceBase

open ZfcIndependentTm.Bootloader

abbrev recordBase : ℤ := -8
def recordInitRho : List Bool := []
abbrev recordInitPad : ℕ := 0

def recordBootLogicalRegs : Fin recordNumRegs → ℕ :=
  fun r => [0, 2, 3, 0, 0, 0, 0, 6, 0].getD r.val 0
def recordBootPhysRegs : Fin recordNumRegs → ℕ :=
  fun r => recordBootLogicalRegs (recordInvPhysReg r)

def recordBootLogicalState : RMState recordNumRegs recordProgLen :=
  { pc := ⟨12, by decide⟩, regs := recordBootLogicalRegs }

def recordBootPhysState : RMState recordNumRegs recordProgLen :=
  { pc := ⟨12, by decide⟩, regs := recordBootPhysRegs }

def recordCanonicalState : RMState recordNumRegs recordProgLen :=
  { pc := ⟨21, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 0, 0, 0, 0].getD r.val 0 }

theorem recordHW_valid : recordHW.checkArithHW recordMachine = true := by decide +kernel

abbrev recordWindowFuel : ℕ := 169

theorem recordInitState_live : recordLive recordBootPhysState.pc = true := by decide +kernel

theorem recordBoot_frame :
    recordBootedZConfig.toConfig =
      (recordHW.frameZConfig recordSitePath recordBase recordInitRho recordBootPhysState.pc
        recordBootPhysState.regs recordInitPad).toConfig :=
  (ZConfig.toConfig_eq_iff _ _).mpr (by decide +kernel)

abbrev recordBootMergeSteps : ℕ := 213

private def recordBootRmCkpt_0 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨19, by decide⟩, regs := fun r => [0, 2, 3, 0, 0, 0, 4, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_1 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2621, by decide⟩, regs := fun r => [1, 3, 3, 0, 0, 0, 5, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_2 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨7, by decide⟩, regs := fun r => [1, 4, 3, 0, 0, 0, 0, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_3 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨34, by decide⟩, regs := fun r => [2, 4, 0, 0, 0, 2, 0, 1, 0].getD r.val 0 }
private def recordBootRmCkpt_4 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2624, by decide⟩, regs := fun r => [2, 2, 0, 0, 0, 5, 0, 0, 1].getD r.val 0 }
private def recordBootRmCkpt_5 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2619, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 0, 1, 0, 0].getD r.val 0 }
private theorem recordBoot_rmSeg_0 :
    ((rmSteps recordLogicalProg 32 recordBootLogicalState).map
      (rmStateEq · recordBootRmCkpt_0)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_1 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_0).map
      (rmStateEq · recordBootRmCkpt_1)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_2 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_1).map
      (rmStateEq · recordBootRmCkpt_2)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_3 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_2).map
      (rmStateEq · recordBootRmCkpt_3)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_4 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_3).map
      (rmStateEq · recordBootRmCkpt_4)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_5 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_4).map
      (rmStateEq · recordBootRmCkpt_5)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_6 :
    ((rmSteps recordLogicalProg 21 recordBootRmCkpt_5).map
      (rmStateEq · recordCanonicalState)).getD false = true := by
  decide +kernel

theorem recordBoot_lift_segments {Q : RMState recordNumRegs recordProgLen → Prop}
    (hstep : ∀ {k : ℕ} {s₁ s₂ : RMState recordNumRegs recordProgLen},
      ((rmSteps recordLogicalProg k s₁).map (rmStateEq · s₂)).getD false = true → Q s₂ → Q s₁)
    (hc : Q recordCanonicalState) :
    Q recordBootLogicalState :=
  hstep recordBoot_rmSeg_0 (hstep recordBoot_rmSeg_1 (hstep recordBoot_rmSeg_2 (hstep recordBoot_rmSeg_3 (hstep recordBoot_rmSeg_4 (hstep recordBoot_rmSeg_5 (hstep recordBoot_rmSeg_6 (hc)))))))

theorem recordBoot_to_canonical :
    RMHalts recordLogicalProg recordBootLogicalState ↔
      RMHalts recordLogicalProg recordCanonicalState :=
  (rmHalts_of_rmStepsEq recordBoot_rmSeg_0).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_1).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_2).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_3).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_4).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_5).trans (rmHalts_of_rmStepsEq recordBoot_rmSeg_6))))))

end RecordInstanceBase


abbrev ghostLen := recordProgLen + 2

def ghostInstr : RMInstr recordNumRegs recordProgLen → RMInstr recordNumRegs ghostLen
  | .inc r p => .inc r (Fin.castAdd 2 p)
  | .decNZ r a b => .decNZ r (Fin.castAdd 2 a) (Fin.castAdd 2 b)
  | .jmp p => .jmp (Fin.castAdd 2 p)
  | .halt => .halt

def ghostProg : RMProg recordNumRegs ghostLen := fun i =>
  if h : i.val < recordProgLen then
    if i.val = 22 then .decNZ 1 27 2626
    else ghostInstr (recordInlineProg ⟨i.val, h⟩)
  else if i.val = 2626 then .inc 5 2627
  else .decNZ 7 27 2626

def ghostPath (i : Fin ghostLen) : List Bool :=
  if h : i.val < recordProgLen then recordSitePath ⟨i.val,h⟩
  else if i.val = 2626 then [true,false,false,false,true,false,true]
  else [true,false,false,false,true,true,true]

def ghostLive (_ : Fin ghostLen) : Bool := true

def ghostLift (s : RMState recordNumRegs recordProgLen) : RMState recordNumRegs ghostLen :=
  ⟨Fin.castAdd 2 s.pc, s.regs⟩

theorem ghost_other {p : Fin recordProgLen} (hp : p.val ≠ 22) :
    ghostProg (Fin.castAdd 2 p) = ghostInstr (recordInlineProg p) := by
  simp [ghostProg, Fin.val_castAdd, p.isLt, hp]

theorem ghost_22 : ghostProg 22 = .decNZ 1 27 2626 := by decide +kernel
theorem ghost_27 : ghostProg 27 = .decNZ 8 28 26 := by decide +kernel
theorem old_22 : recordInlineProg 22 = .jmp 28 := by decide +kernel

def ghostG (p : Fin recordProgLen) : List (Fin recordNumRegs) :=
  let n := p.val
  if n = 21 || n = 22 || n = 2545 || n = 2601 || n = 2617 then [1,8]
  else if n = 19 || n = 20 || (2534 ≤ n && n ≤ 2544) ||
      (2590 ≤ n && n ≤ 2600) || (2612 ≤ n && n ≤ 2616) then [1]
  else []

def ghostMem (i : Fin recordNumRegs) (g : List (Fin recordNumRegs)) : Bool :=
  g.any fun j => decide (i = j)

theorem ghostMem_true (i : Fin recordNumRegs) (g : List (Fin recordNumRegs)) :
    ghostMem i g = true ↔ i ∈ g := by
  induction g with
  | nil => simp [ghostMem]
  | cons x xs ih =>
    unfold ghostMem at *
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, ih]

def ghostClose (p : Fin recordProgLen) : Bool :=
  let g := ghostG p
  match recordInlineProg p with
  | .inc r n => (ghostG n).all fun i => decide (i ≠ r) && ghostMem i g
  | .decNZ r m n => ((ghostG m).all fun i => decide (i = r) || ghostMem i g) &&
                       ((ghostG n).all fun i => decide (i ≠ r) && ghostMem i g)
  | .jmp n => (ghostG n).all fun i => ghostMem i g
  | .halt => true

theorem ghostG_22 : ghostG 22 = [1,8] := by decide +kernel
theorem ghostG_init : ghostG recordBootPhysState.pc = [] := by decide +kernel

end ZfcIndependentTm.VMCorrectness
