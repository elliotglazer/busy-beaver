module
public import P201MachineControlComplete
public import P201MachineFrame
public import P201MachineWordEncoding

@[expose] public section

namespace P201.CanonicalControl

open NF210 NF210.TM P201.Control P201.Frame

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def windowWord (pc : Nat) : List Bool :=
  List.replicate 8 false ++ (true :: addressBits pc) ++
    List.replicate (40-(addressBits pc).length) false

def maskCheck (pc : Nat) : Bool :=
  let s := Source.siteAt pc
  decide ((addressBits pc).length ≤ 39 ∧
    BitsWord.encode (windowWord pc) = pathMask s.address ∧
    (isControl s = true → Source.destination (targetAddress s) < 3446))

def checkRange (lo size : Nat) := (List.range size).all fun j => maskCheck (lo+j)

theorem checked_in_range {lo size i : Nat} (ok : checkRange lo size = true)
    (lower : lo ≤ i) (upper : i < lo+size) : maskCheck i = true := by
  have h := List.all_eq_true.mp ok (i-lo) (List.mem_range.mpr (by omega))
  simpa only [show lo+(i-lo) = i by omega] using h

end P201.CanonicalControl
