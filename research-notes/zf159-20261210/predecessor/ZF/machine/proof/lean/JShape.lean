/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import JMachineDef
import Cryptids.Semantics.PA.Adequacy
import Cryptids.Semantics.PA.Zf173.PAHaltsBridge

namespace Chime161
open ConjectureMachines
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1


set_option maxHeartbeats 2000000

/-- Direct second representation of the Chime table with SHA256 77318ee0590ee79126637b9b6e9f25aef6e3c93a17b72922e88336f4ca2f311b. -/
def rows : List (List (Option (Fin 2 × Turing.Dir × Fin 161))) :=
  [[some (1,.left,101), some (1,.left,135)],
   [some (1,.right,3), some (0,.left,44)],
   [some (0,.right,28), some (1,.left,3)],
   [some (0,.right,6), some (0,.right,5)],
   [some (1,.right,27), some (1,.left,1)],
   [some (0,.right,4), some (1,.left,5)],
   [some (0,.right,2), some (1,.right,6)],
   [some (0,.left,44), some (1,.left,7)],
   [some (0,.left,7), some (1,.left,8)],
   [some (0,.left,8), some (1,.left,9)],
   [some (0,.left,9), some (1,.left,10)],
   [some (0,.left,10), some (1,.left,11)],
   [some (0,.left,11), some (1,.left,12)],
   [some (0,.left,12), some (1,.left,13)],
   [some (0,.left,13), some (1,.left,14)],
   [some (0,.left,14), some (1,.left,15)],
   [some (0,.left,15), some (1,.left,16)],
   [some (0,.left,2), some (1,.left,17)],
   [some (0,.left,17), some (1,.left,18)],
   [some (0,.left,18), some (1,.left,19)],
   [some (0,.left,19), some (1,.left,20)],
   [some (0,.left,20), some (1,.left,21)],
   [some (0,.left,21), some (1,.left,22)],
   [some (0,.left,22), some (1,.left,23)],
   [some (0,.left,23), some (1,.left,24)],
   [some (0,.left,24), some (1,.left,25)],
   [some (0,.left,25), some (1,.left,26)],
   [some (0,.right,143), some (1,.right,27)],
   [some (1,.right,29), some (1,.right,28)],
   [some (0,.left,28), some (0,.right,143)],
   [some (0,.right,27), some (1,.left,138)],
   [some (0,.right,27), some (1,.left,32)],
   [some (0,.left,95), some (1,.left,138)],
   [some (1,.right,131), some (0,.left,26)],
   [some (0,.right,118), some (0,.right,24)],
   [some (1,.left,112), some (1,.left,43)],
   [some (0,.left,142), some (1,.left,142)],
   [some (1,.right,20), some (1,.left,36)],
   [some (0,.left,37), some (1,.left,116)],
   [some (0,.left,38), some (1,.left,141)],
   [some (0,.right,91), some (1,.left,111)],
   [some (0,.left,144), some (1,.left,139)],
   [some (0,.right,104), some (0,.right,119)],
   [some (0,.left,42), some (0,.left,22)],
   [some (1,.left,1), some (1,.left,44)],
   [some (0,.left,137), some (1,.left,0)],
   [some (0,.left,135), some (1,.left,127)],
   [some (0,.left,46), some (1,.left,45)],
   [some (0,.left,126), some (1,.left,129)],
   [some (0,.left,135), some (1,.left,113)],
   [some (0,.left,49), some (1,.right,52)],
   [some (0,.left,74), some (1,.left,75)],
   [some (0,.left,54), some (1,.left,67)],
   [some (0,.left,83), some (1,.right,130)],
   [some (0,.left,40), some (1,.left,41)],
   [some (0,.left,85), some (1,.left,133)],
   [some (1,.right,142), some (1,.left,144)],
   [some (0,.left,120), some (1,.left,66)],
   [some (0,.left,142), some (1,.left,79)],
   [some (0,.left,68), some (1,.left,39)],
   [some (0,.left,52), some (1,.left,72)],
   [some (0,.left,76), some (1,.left,158)],
   [some (0,.left,153), some (1,.left,78)],
   [some (0,.left,152), some (1,.left,59)],
   [some (0,.left,53), some (1,.left,53)],
   [some (0,.left,43), some (1,.left,132)],
   [some (0,.right,78), some (1,.right,133)],
   [some (0,.right,75), some (1,.left,126)],
   [some (0,.left,124), some (1,.left,72)],
   [some (0,.left,47), some (1,.left,65)],
   [some (0,.left,148), some (1,.left,58)],
   [some (0,.right,59), some (1,.right,72)],
   [some (0,.right,62), some (1,.left,91)],
   [some (0,.left,127), some (1,.right,66)],
   [some (0,.left,151), some (1,.left,82)],
   [some (0,.left,132), some (1,.right,52)],
   [some (0,.left,150), some (1,.left,83)],
   [some (0,.left,78), some (1,.left,156)],
   [some (0,.left,56), some (1,.right,82)],
   [some (0,.left,156), some (1,.left,129)],
   [some (0,.left,155), some (1,.left,130)],
   [some (0,.left,149), some (1,.left,160)],
   [some (0,.left,66), some (1,.right,123)],
   [some (0,.right,82), some (1,.left,66)],
   [some (0,.left,55), some (1,.left,140)],
   [some (0,.left,58), some (1,.left,62)],
   [some (0,.left,125), some (1,.left,60)],
   [some (0,.left,86), some (0,.left,22)],
   [some (0,.left,50), some (1,.left,87)],
   [some (0,.left,48), some (1,.left,88)],
   [some (0,.left,89), some (0,.left,22)],
   [some (0,.left,118), some (1,.right,50)],
   [some (0,.left,91), some (1,.left,90)],
   [some (0,.left,92), some (1,.left,122)],
   [some (0,.right,105), some (1,.left,93)],
   [some (0,.left,94), some (1,.left,109)],
   [some (1,.right,96), some (1,.right,29)],
   [some (1,.right,96), some (1,.left,99)],
   [some (0,.left,26), some (0,.left,27)],
   [some (1,.right,118), some (1,.left,98)],
   [some (0,.left,97), some (1,.right,115)],
   [some (0,.left,84), some (1,.right,103)],
   [some (0,.left,137), some (1,.left,33)],
   [some (1,.right,9), some (0,.right,21)],
   [some (0,.left,121), some (0,.right,22)],
   [some (0,.left,42), some (0,.right,26)],
   [some (1,.right,12), some (0,.right,21)],
   [some (0,.left,33), some (1,.left,147)],
   [none, some (1,.left,135)],
   [some (0,.left,73), some (1,.left,108)],
   [some (0,.right,141), some (1,.right,147)],
   [some (0,.left,103), some (1,.left,110)],
   [some (1,.right,119), some (0,.right,135)],
   [some (1,.left,16), some (0,.left,20)],
   [some (0,.left,113), some (1,.left,33)],
   [some (1,.left,26), some (1,.left,114)],
   [some (0,.left,115), some (0,.left,10)],
   [some (0,.left,106), some (1,.right,39)],
   [some (0,.left,127), some (1,.left,105)],
   [some (0,.right,12), some (0,.right,14)],
   [some (0,.left,159), some (1,.left,39)],
   [some (1,.right,113), some (1,.left,102)],
   [some (0,.left,139), some (1,.left,107)],
   [some (0,.left,70), some (1,.left,51)],
   [some (0,.left,39), some (1,.right,159)],
   [some (0,.left,61), some (1,.left,79)],
   [some (0,.left,35), some (1,.left,145)],
   [some (1,.left,15), some (1,.right,128)],
   [some (0,.left,33), some (1,.left,34)],
   [some (0,.left,128), some (1,.left,145)],
   [some (0,.left,66), some (1,.right,81)],
   [some (0,.right,15), some (1,.right,101)],
   [some (0,.left,71), some (1,.left,129)],
   [some (0,.left,77), some (1,.left,72)],
   [some (0,.left,81), some (1,.left,58)],
   [some (0,.left,100), some (0,.left,99)],
   [some (0,.right,143), some (1,.right,143)],
   [some (1,.left,16), some (1,.right,117)],
   [some (0,.right,27), some (1,.left,31)],
   [some (1,.left,112), some (1,.left,111)],
   [some (0,.right,53), some (1,.left,39)],
   [some (0,.left,106), some (1,.left,104)],
   [some (1,.right,142), some (0,.left,10)],
   [some (0,.left,30), some (1,.right,136)],
   [some (0,.left,39), some (1,.left,129)],
   [some (0,.left,117), some (1,.left,137)],
   [some (0,.right,101), some (0,.left,18)],
   [some (0,.left,105), some (1,.left,146)],
   [some (0,.left,78), some (1,.left,77)],
   [some (0,.left,80), some (1,.left,68)],
   [some (0,.left,154), some (1,.left,63)],
   [some (0,.left,66), some (1,.left,120)],
   [some (0,.left,123), some (1,.left,59)],
   [some (0,.left,57), some (1,.left,132)],
   [some (0,.left,134), some (1,.left,64)],
   [some (0,.left,69), some (1,.left,140)],
   [some (0,.left,39), some (1,.left,126)],
   [some (0,.left,67), some (1,.left,142)],
   [some (0,.left,84), some (1,.left,66)],
   [some (0,.left,157), some (1,.left,67)],
   [some (0,.left,70), some (1,.left,140)]]

def machine : Machine 161 2 := Machine.ofRows rows

private def checkTMCompat {N : ℕ} (tm : ZfcIndependentTm.TM N)
    (cm : ConjectureMachines.Machine N 2) : Bool :=
  (List.finRange N).all fun q =>
    [false, true].all fun b =>
      let h : Fin 2 := if b then 1 else 0
      match cm.transition q h with
      | none => (tm.trans q b).next.isNone
      | some (w, d, q') =>
        ((tm.trans q b).next == some q') &&
        ((tm.trans q b).write == (w == 1)) &&
        ((tm.trans q b).dir == (match d with | .left => .L | .right => .R))

private theorem tmCompat_of_check {N : ℕ} {tm : ZfcIndependentTm.TM N}
    {cm : ConjectureMachines.Machine N 2} (h : checkTMCompat tm cm = true) :
    TMCompat tm cm := by
  intro q b
  unfold checkTMCompat at h
  rw [List.all_eq_true] at h
  have hq := h q (List.mem_finRange q)
  rw [List.all_eq_true] at hq
  have hb : b ∈ [false, true] := by cases b <;> simp
  have hqb := hq b hb
  dsimp only at hqb ⊢
  cases htr : cm.transition q (if b then 1 else 0) with
  | none =>
    rw [htr] at hqb
    exact Option.isNone_iff_eq_none.mp hqb
  | some val =>
    rcases val with ⟨w, d, q'⟩
    rw [htr] at hqb
    simp only [Bool.and_eq_true, beq_iff_eq] at hqb
    exact ⟨hqb.1.1, hqb.1.2, hqb.2⟩


theorem compat : TMCompat ZfcIndependentTm.jrecordMachine machine :=
  tmCompat_of_check (by decide +kernel)


theorem std : Halts machine ↔ mHalts ℕ machine :=
  (paHalts_holds_iff_halts machine (fun _ => 0)).symm.trans
    ((holdsIn_nat_iff (fun _ => 0) (paHalts machine)).symm.trans
      ((PAM.holdsIn_iff_raw (fun _ => (⟨0⟩ : PAM ℕ)) (paHalts machine)).symm.trans
        (paHalts_holdsIn_iff machine _)))

#check machine
#check ZfcIndependentTm.jrecordMachine_numStates
#print axioms compat
#print axioms std
end Chime161
