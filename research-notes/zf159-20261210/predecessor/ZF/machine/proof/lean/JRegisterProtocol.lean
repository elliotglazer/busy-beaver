/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Modified in place from `ZF192/ProofSources/ZF192/Machine/RegisterProtocol.lean` in James Chang's
MIT-licensed `ZF192`
(`https://github.com/jamesyc/BusyBeaver`, commit
`bd3f7575b2277addb6c043201b0404d6016564be`).
See `third_party/jamesyc_busybeaver/LICENSE` and `README.md`.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import JMachineDef
public import ZfThirdParty.FrameLayout
public import JTreeData
public import ZfThirdParty.RegisterProtocol

/-!
# Parametric 7-State Leftward-Shifting Arithmetic Protocol (`ZfThirdParty.RegisterProtocol`)

Parametric generalization of James Chang's `ZF192` register protocol: `LeftShiftArithHW`
hardware state-table specification, decidable chain/core checkers (`checkChains`,
`checkCore`, `checkArithHW`), constructive `zsteps_*` arithmetic backend lemmas, and the
161-state hardware state map (`jrecordHW`).
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

def jrecordHW : LeftShiftArithHW jrecordNumStates jrecordNumRegs where
  root := ⟨95, by decide⟩
  copy0 := ⟨44, by decide⟩
  copy1 := ⟨1, by decide⟩
  delBegin := ⟨2, by decide⟩
  delTest := ⟨3, by decide⟩
  retS := ⟨5, by decide⟩
  retZ := ⟨6, by decide⟩
  gateArith := ⟨4, by decide⟩
  readSuccess := ⟨27, by decide⟩
  readZero := ⟨28, by decide⟩
  chainI := fun j => match j with
    | 0 => ⟨44, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨8, by decide⟩
    | 3 => ⟨9, by decide⟩
    | 4 => ⟨10, by decide⟩
    | 5 => ⟨11, by decide⟩
    | 6 => ⟨12, by decide⟩
    | 7 => ⟨13, by decide⟩
    | 8 => ⟨14, by decide⟩
    | 9 => ⟨15, by decide⟩
    | 10 => ⟨16, by decide⟩
    | _ => ⟨44, by decide⟩
  chainD := fun j => match j with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨17, by decide⟩
    | 2 => ⟨18, by decide⟩
    | 3 => ⟨19, by decide⟩
    | 4 => ⟨20, by decide⟩
    | 5 => ⟨21, by decide⟩
    | 6 => ⟨22, by decide⟩
    | 7 => ⟨23, by decide⟩
    | 8 => ⟨24, by decide⟩
    | 9 => ⟨25, by decide⟩
    | 10 => ⟨26, by decide⟩
    | _ => ⟨2, by decide⟩
  winWidth := 39
  homeGuard := [false, true, true, true, true, true, true, false]

end ZfcIndependentTm.VMCorrectness
