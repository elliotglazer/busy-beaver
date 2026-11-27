module
public import Q218.CheckCoverage

#print axioms Q218.CheckCoverage.target_sound
#print axioms Q218.CheckCoverage.implements_inc
#print axioms Q218.CheckCoverage.implements_jump
#print axioms Q218.CheckCoverage.implements_dec
#print axioms Q218.CheckCoverage.implements_halt
#print axioms Q218.CheckCoverage.checked_instruction
#print axioms Q218.CheckCoverage.checked_at
#print axioms Q218.CheckCoverage.coverage_of_checks
#print axioms Q218.CheckCoverage.block_sound
#check Q218.CheckCoverage.Coverage
#check Q218.CheckCoverage.checked_at

-- Reuse the accepted site28 proof, without rerunning its symbolic execution.
example : Q218.CheckCoverage.Implements 28 (.inc 8 (some 29)) := by
  apply Q218.CheckCoverage.implements_inc 240 28 8 (some 29) 0
  unfold Q218.CheckCoverage.targetCheck
  split
  next h =>
    apply Bool.and_eq_true_iff.mpr
    constructor
    · change decide ((Q218.Program.path 29).length <= 38) = true
      rw [Q218.Program.path29]
      decide
    · change Q218.RuntimeContracts.check 240
        ⟨none, Q218.RuntimeContracts.rootFrame (Q218.Program.path 28),
          Q218.RuntimeContracts.rootFrame (Q218.Program.path 29) 0 (.inc 1)⟩ = true
      rw [Q218.Program.path28, Q218.Program.path29]
      exact Q218.SourceSite28.checked
  next h => exact False.elim (h (by decide))
