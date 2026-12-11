/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
meta import Lean.Elab.Term

/-!
# Compile-Time Balanced BST Loader for the 161-State ZF Consistency Turing Machine (`zf_173`)

Loads the 161-state, 2-symbol, 1-tape standard Busy Beaver Turing machine transition table from
`table.tm` at elaboration time and synthesizes a balanced
binary-search dispatch tree (`O(log N)` pure-kernel reduction, zero axioms).

This instance uses the command clock, two-push automatic SHIFT and the
eight-address comparison. Its untrusted data file is the 161-row table
documented in the December 5 checkpoint. The loader and its original copyright
are retained from the earlier public construction.
-/

meta section
namespace ZfcIndependentTm.JMachineLoader
open Lean Elab Term

private def parseTmCell (numStates : Nat) (cell : String) : TermElabM (TSyntax `term) := do
  if cell == "---" then
    `(ZfcIndependentTm.Transition.halt false ZfcIndependentTm.Dir.L)
  else
    match cell.toList with
    | wChar :: dChar :: rest =>
      let wStx ← match wChar with
        | '0' => `(false)
        | '1' => `(true)
        | _ => throwError "Invalid write symbol in transition cell: {cell}"
      let dStx ← match dChar with
        | 'L' => `(ZfcIndependentTm.Dir.L)
        | 'R' => `(ZfcIndependentTm.Dir.R)
        | _ => throwError "Invalid direction in transition cell: {cell}"
      let some q := (String.ofList rest).toNat?
        | throwError "Invalid destination state in transition cell: {cell}"
      if q >= numStates then
        throwError "Out-of-range destination state in transition cell: {cell}"
      let qLit := Syntax.mkNumLit (toString q)
      `(ZfcIndependentTm.Transition.go $wStx $dStx ⟨$qLit, by decide⟩)
    | _ => throwError "Malformed transition cell: {cell}"

private def buildBst (rows : Array (TSyntax `term × TSyntax `term))
    (s b : Ident) : Nat → Nat → Nat → TermElabM (TSyntax `term)
  | 0, _, _ => throwError "BST elaboration fuel exhausted"
  | fuel + 1, lo, hi => do
    if lo + 1 ≥ hi then
      match rows[lo]? with
      | some (t0, t1) => `(if $b then $t1 else $t0)
      | none => throwError "Transition table row out of bounds: {lo}"
    else
      let mid := (lo + hi) / 2
      let midLit := Syntax.mkNumLit (toString mid)
      let leftStx ← buildBst rows s b fuel lo mid
      let rightStx ← buildBst rows s b fuel mid hi
      `(if ($s).val < $midLit then $leftStx else $rightStx)

scoped elab "load_jtm_bst% " path:str : term <= expectedType? => do
  let contents ← liftM (m := IO) (IO.FS.readFile path.getString)
  let lines := (contents.splitOn "\n").filterMap fun rawLine =>
    let line := ((rawLine.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then none else some line
  if lines.isEmpty then throwError "Empty transition table"
  let numStates := lines.length
  let mut rows : Array (TSyntax `term × TSyntax `term) := #[]
  for line in lines do
    match (line.splitOn " ").filter (fun s => !s.isEmpty) with
    | [c0, c1] =>
      let t0 ← parseTmCell numStates c0
      let t1 ← parseTmCell numStates c1
      rows := rows.push (t0, t1)
    | _ => throwError "Expected 2 columns in transition table line: {line}"
  let sIdent := mkIdent `s
  let bIdent := mkIdent `b
  let body ← buildBst rows sIdent bIdent (numStates + 1) 0 numStates
  let nLit := Syntax.mkNumLit (toString numStates)
  elabTerm (← `(({ trans := fun $sIdent $bIdent => $body } : ZfcIndependentTm.TM $nLit)))
    expectedType?

end ZfcIndependentTm.JMachineLoader
end

@[expose] public section

namespace ZfcIndependentTm

/-- Exact Busy Beaver state count of `jrecordMachine`. -/
abbrev jrecordNumStates : ℕ := 161

instance : NeZero jrecordNumStates := ⟨by decide⟩

open scoped ZfcIndependentTm.JMachineLoader in
/-- The 161-state, 2-symbol standard Busy Beaver Turing machine loaded from
`table.tm` into a balanced `O(log N)` BST. -/
def jrecordMachine : TM jrecordNumStates :=
  load_jtm_bst% "table.tm"

theorem jrecordMachine_numStates : jrecordMachine.numStates = 161 := rfl

/-- Strictly fewer states than the 192-state `ZF192` record (`[]` axioms). -/
theorem jrecordMachine_beats_record : jrecordMachine.numStates < 192 := by decide

end ZfcIndependentTm
