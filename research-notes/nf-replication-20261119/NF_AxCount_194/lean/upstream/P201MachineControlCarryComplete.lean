module
public import P201CarryWitness
public meta import P201CarryWitness
public import Q201CarryCoverage
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
open KernelRightShift
theorem carryCases_verified : carryCases.all verified = true := by native_decide
theorem coverage : carryCases.map (fun c => key c.pc c.zero) = keysBetween 0 6892 := carry_coverage_pure
theorem all_arithmetic_returns (pc : Nat) (hi : pc < 3446) (zero : Bool)
    (hs : selected pc zero = true) (extra : Nat) (space : 48 ≤ (initialWord pc zero).length+extra) :
    ∃ t, WordRun (entryState zero) 13 (ready pc zero extra) (restored pc zero extra)
      (startHead pc) (before (shifted pc zero)+1 : Nat) t := by
  have bnd : key pc zero < 6892 := by cases zero <;> simp [key] <;> omega
  exact from_block carryCases 0 6892 carryCases_verified coverage pc zero hs (by omega) (by omega) extra space
end P201.Carry
