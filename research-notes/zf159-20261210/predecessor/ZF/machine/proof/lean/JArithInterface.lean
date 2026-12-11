/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Cryptids.Zf173.Core.ArithInterface
public import JMachineDef
public import JVMCorrectnessBase
@[expose] public section
namespace ZfcIndependentTm.Sigma1
open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.VMCorrectness
/-- Initial canonical `ArithRMState` of `jrecordLogicalProg` inside `A`. -/
def jarithRecordCanonicalState (A : Type) [L_arith.Structure A] :
    ArithRMState A jrecordNumRegs jrecordProgLen :=
  ArithRMState.ofNat A jrecordCanonicalState

end ZfcIndependentTm.Sigma1
