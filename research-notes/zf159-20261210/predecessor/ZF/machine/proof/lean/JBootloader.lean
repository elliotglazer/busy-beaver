/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Cryptids.Zf173.Core.Bootloader
public import JMachineDef
@[expose] public section
namespace ZfcIndependentTm.Bootloader
open ZfcIndependentTm

/- Each equality is checked by kernel reduction of the ordinary zipper steps
   from the previous checkpoint. The final conversion uses the ordinary
   two-sided tape. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def jrecordBootedZConfig : ZConfig jrecordNumStates :=
  ⟨some ⟨95, by decide⟩, (-8 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false], false, [false, true, true, true, true, true, true, false]⟩⟩

private def raw161_512 : ZConfig jrecordNumStates :=
  ⟨some ⟨95, by decide⟩, (-8 : ℤ), ⟨[true, false, false, false, true, false, true, true, true, false, false, true, false, false, true, true, false, true, true, true, false, false, false, false, true, false, true], false, [false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_512 : jrecordMachine.zsteps 512 ZConfig.init = raw161_512 := by
  decide +kernel

private def raw161_1024 : ZConfig jrecordNumStates :=
  ⟨some ⟨143, by decide⟩, (0 : ℤ), ⟨[true, true, true, true, true, true, false, false, true, false, false, false, true, true, true, true, true, false, false, true, true, true, false, false, true, true, true, true, false, true, true, true, true, false, true, false, true, false, true, true, false, false, true], false, []⟩⟩
private theorem jrawStep_1024 : jrecordMachine.zsteps 512 raw161_512 = raw161_1024 := by
  decide +kernel

private def raw161_1536 : ZConfig jrecordNumStates :=
  ⟨some ⟨27, by decide⟩, (-14 : ℤ), ⟨[true, true, false, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, false, true, false, true, false, true, false, true, false, true, true], false, [true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_1536 : jrecordMachine.zsteps 512 raw161_1024 = raw161_1536 := by
  decide +kernel

private def raw161_2048 : ZConfig jrecordNumStates :=
  ⟨some ⟨143, by decide⟩, (-2 : ℤ), ⟨[true, true, true, true, false, false, true, false, false, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true], true, [true, false]⟩⟩
private theorem jrawStep_2048 : jrecordMachine.zsteps 512 raw161_1536 = raw161_2048 := by
  decide +kernel

private def raw161_2560 : ZConfig jrecordNumStates :=
  ⟨some ⟨9, by decide⟩, (-22 : ℤ), ⟨[true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true], true, [true, true, true, true, true, false, false, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_2560 : jrecordMachine.zsteps 512 raw161_2048 = raw161_2560 := by
  decide +kernel

private def raw161_3072 : ZConfig jrecordNumStates :=
  ⟨some ⟨16, by decide⟩, (-18 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true], true, [true, true, true, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_3072 : jrecordMachine.zsteps 512 raw161_2560 = raw161_3072 := by
  decide +kernel

private def raw161_3584 : ZConfig jrecordNumStates :=
  ⟨some ⟨5, by decide⟩, (-38 : ℤ), ⟨[false, true, true, false, true, true, true, true, true, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true], true, [true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_3584 : jrecordMachine.zsteps 512 raw161_3072 = raw161_3584 := by
  decide +kernel

private def raw161_4096 : ZConfig jrecordNumStates :=
  ⟨some ⟨8, by decide⟩, (-40 : ℤ), ⟨[true, true, true, false, true, true, true, true, true, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true], true, [true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_4096 : jrecordMachine.zsteps 512 raw161_3584 = raw161_4096 := by
  decide +kernel

private def raw161_4608 : ZConfig jrecordNumStates :=
  ⟨some ⟨28, by decide⟩, (-38 : ℤ), ⟨[false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true], true, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_4608 : jrecordMachine.zsteps 512 raw161_4096 = raw161_4608 := by
  decide +kernel

private def raw161_5120 : ZConfig jrecordNumStates :=
  ⟨some ⟨26, by decide⟩, (-18 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true], true, [true, true, true, false, false, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_5120 : jrecordMachine.zsteps 512 raw161_4608 = raw161_5120 := by
  decide +kernel

private def raw161_5632 : ZConfig jrecordNumStates :=
  ⟨some ⟨18, by decide⟩, (-70 : ℤ), ⟨[true, true, true, false, true], false, [true, false, true, false, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_5632 : jrecordMachine.zsteps 512 raw161_5120 = raw161_5632 := by
  decide +kernel

private def raw161_6144 : ZConfig jrecordNumStates :=
  ⟨some ⟨1, by decide⟩, (-54 : ℤ), ⟨[true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true], false, [true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_6144 : jrecordMachine.zsteps 512 raw161_5632 = raw161_6144 := by
  decide +kernel

private def raw161_6656 : ZConfig jrecordNumStates :=
  ⟨some ⟨143, by decide⟩, (-8 : ℤ), ⟨[true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true], true, [false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_6656 : jrecordMachine.zsteps 512 raw161_6144 = raw161_6656 := by
  decide +kernel

private def raw161_7168 : ZConfig jrecordNumStates :=
  ⟨some ⟨3, by decide⟩, (-54 : ℤ), ⟨[true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false], false, [true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, true, true, true, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_7168 : jrecordMachine.zsteps 512 raw161_6656 = raw161_7168 := by
  decide +kernel

private def raw161_7680 : ZConfig jrecordNumStates :=
  ⟨some ⟨5, by decide⟩, (-62 : ℤ), ⟨[false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true], false, [true, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_7680 : jrecordMachine.zsteps 512 raw161_7168 = raw161_7680 := by
  decide +kernel

private def raw161_8192 : ZConfig jrecordNumStates :=
  ⟨some ⟨19, by decide⟩, (-14 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true], true, [true, false, false, true, false, true, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_8192 : jrecordMachine.zsteps 512 raw161_7680 = raw161_8192 := by
  decide +kernel

private def raw161_8704 : ZConfig jrecordNumStates :=
  ⟨some ⟨27, by decide⟩, (-14 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, true, false, true, false, true, false, true, false, true, false, true], true, [true, false, false, true, false, true, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_8704 : jrecordMachine.zsteps 512 raw161_8192 = raw161_8704 := by
  decide +kernel

private def raw161_9216 : ZConfig jrecordNumStates :=
  ⟨some ⟨44, by decide⟩, (-80 : ℤ), ⟨[true, false, true, false, true], false, [false, true, false, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_9216 : jrecordMachine.zsteps 512 raw161_8704 = raw161_9216 := by
  decide +kernel

private def raw161_9728 : ZConfig jrecordNumStates :=
  ⟨some ⟨5, by decide⟩, (-60 : ℤ), ⟨[false, true, true, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true], true, [false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false]⟩⟩
private theorem jrawStep_9728 : jrecordMachine.zsteps 512 raw161_9216 = raw161_9728 := by
  decide +kernel

private theorem jrawStep_10156 : jrecordMachine.zsteps 428 raw161_9728 = jrecordBootedZConfig := by
  decide +kernel

theorem jrawStartup : jrecordMachine.zsteps 10156 ZConfig.init = jrecordBootedZConfig := by
  rw [show 10156 = 512 + 9644 by rfl, TM.zsteps_add, jrawStep_512]
  rw [show 9644 = 512 + 9132 by rfl, TM.zsteps_add, jrawStep_1024]
  rw [show 9132 = 512 + 8620 by rfl, TM.zsteps_add, jrawStep_1536]
  rw [show 8620 = 512 + 8108 by rfl, TM.zsteps_add, jrawStep_2048]
  rw [show 8108 = 512 + 7596 by rfl, TM.zsteps_add, jrawStep_2560]
  rw [show 7596 = 512 + 7084 by rfl, TM.zsteps_add, jrawStep_3072]
  rw [show 7084 = 512 + 6572 by rfl, TM.zsteps_add, jrawStep_3584]
  rw [show 6572 = 512 + 6060 by rfl, TM.zsteps_add, jrawStep_4096]
  rw [show 6060 = 512 + 5548 by rfl, TM.zsteps_add, jrawStep_4608]
  rw [show 5548 = 512 + 5036 by rfl, TM.zsteps_add, jrawStep_5120]
  rw [show 5036 = 512 + 4524 by rfl, TM.zsteps_add, jrawStep_5632]
  rw [show 4524 = 512 + 4012 by rfl, TM.zsteps_add, jrawStep_6144]
  rw [show 4012 = 512 + 3500 by rfl, TM.zsteps_add, jrawStep_6656]
  rw [show 3500 = 512 + 2988 by rfl, TM.zsteps_add, jrawStep_7168]
  rw [show 2988 = 512 + 2476 by rfl, TM.zsteps_add, jrawStep_7680]
  rw [show 2476 = 512 + 1964 by rfl, TM.zsteps_add, jrawStep_8192]
  rw [show 1964 = 512 + 1452 by rfl, TM.zsteps_add, jrawStep_8704]
  rw [show 1452 = 512 + 940 by rfl, TM.zsteps_add, jrawStep_9216]
  rw [show 940 = 512 + 428 by rfl, TM.zsteps_add, jrawStep_9728]
  exact jrawStep_10156

theorem jrawStartupConfig :
    jrecordMachine.steps 10156 Config.init = jrecordBootedZConfig.toConfig := by
  rw [← ZConfig.init_toConfig, ← TM.zsteps_toConfig, jrawStartup]

theorem jrecordMachine_boot :
    jrecordMachine.Reaches Config.init jrecordBootedZConfig.toConfig := by
  rw [← ZConfig.init_toConfig]
  exact TM.reaches_of_zsteps jrawStartup
end ZfcIndependentTm.Bootloader
