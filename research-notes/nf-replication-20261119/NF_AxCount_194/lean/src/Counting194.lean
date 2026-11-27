module
public import C195Coverage
public import Counting196
public import P194End
@[expose] public section
namespace Counting194
open NF210

theorem halts_iff_original_goal :
    TM.Halts CS194.Table.machine CS194.Table.start ↔ C201.Deriv 3 := by
  have b := C194.Physical.blank_iff_signed_of_realizes P194.Physical.realizes
  have s := (C195.Register.bootstrap_halts_at C195.Register.advance_steps194).symm.trans
    C195.Register.signed_source_halts_iff_goal
  exact (b.trans s).trans (C200.deriv_iff_reference _)

theorem halts_iff_196 :
    TM.Halts CS194.Table.machine CS194.Table.start ↔
    TM.Halts CS196.Table.machine CS196.Table.start :=
  halts_iff_original_goal.trans Counting196.halts_iff_original_goal.symm

theorem halts_iff_199 :
    TM.Halts CS194.Table.machine CS194.Table.start ↔
    TM.Halts CS199.Table.machine CS199.Table.start :=
  halts_iff_original_goal.trans Counting197.halts_iff_original_goal.symm |>.trans
    Counting197.halts_iff_199

/-- The literal physical machine realizes the same source used in the
    command-level proof that every derivable conclusion is buildable. -/
theorem realizes_proof_search : CS194.PhysicalRealization := P194.Physical.realizes

theorem same_buildable_conclusions_199 (x : Nat) :
    (∃ w, C195.Builds x w) ↔ ∃ w, C200.Builds x w :=
  Counting195.same_buildable_conclusions_199 x

theorem same_buildable_conclusions_196 (x : Nat) :
    (∃ w, C195.Builds x w) ↔ ∃ w, C197.Builds x w :=
  Counting195.same_buildable_conclusions_196 x

end Counting194
#print axioms Counting194.halts_iff_original_goal
#print axioms Counting194.halts_iff_196
#print axioms Counting194.halts_iff_199
#print axioms Counting194.same_buildable_conclusions_199
