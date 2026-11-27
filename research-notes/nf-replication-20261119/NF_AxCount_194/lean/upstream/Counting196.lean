module
public import Counting197
public import P196End
public import C201Counting
@[expose] public section
namespace Counting196
open NF210
/-- On their literal blank tapes, the two binary tables have the same
    nonhalting, equivalently the same Counting-chart model, criterion. -/
theorem binary_iff_counting_chart :
    (¬ TM.Halts CS196.Table.machine CS196.Table.start) ↔
       ∃ M : Type, Nonempty (NF201.GroundChart.Chart M) :=
  P196.Physical.blank_countermodel.trans C201.ground_model_iff_chart

theorem halts_iff_reference :
    TM.Halts CS196.Table.machine CS196.Table.start ↔
    TM.Halts CS201.Table.machine CS201.Table.start := by
  classical
  simpa using not_congr (binary_iff_counting_chart.trans C201.binary_iff_counting_chart.symm)

/-- The numeral tested on the 196-state physical machine is precisely the
    original ten-row calculus's goal. This theorem also fixes the proof rule. -/
theorem halts_iff_original_goal :
    TM.Halts CS196.Table.machine CS196.Table.start ↔ C201.Deriv 3 := by
  have b := C196.Physical.blank_iff_signed_of_realizes P196.Physical.realizes
  have s := (C196.Register.bootstrap_halts_at C196.Register.advance_steps196).symm.trans
    C196.Register.signed_source_halts_iff_goal
  exact (b.trans s).trans (C200.deriv_iff_reference _)
/-- Both literal tables search the same calculus. -/
theorem halts_iff_197 :
    TM.Halts CS196.Table.machine CS196.Table.start ↔
    TM.Halts CS197.Table.machine CS197.Table.start :=
  halts_iff_original_goal.trans Counting197.halts_iff_original_goal.symm

theorem halts_iff_199 :
    TM.Halts CS196.Table.machine CS196.Table.start ↔
    TM.Halts CS199.Table.machine CS199.Table.start :=
  halts_iff_197.trans Counting197.halts_iff_199

/-- At instruction 10 the two literal register programs decode the same command
and reach the same proof state with the same unread input, for every initial proof state. -/
theorem same_encoded_command (n : Nat) (c : NF192.ProofSearch.Command) (tail : Nat) (s : C197.State) :
    let start := C197.Register.atFrame 10 (C197.Register.registers n (NF192.SourceFields.assemble c tail) s)
    let finish := C197.Register.after n tail (C197.one c s)
    C196.Register.Moves start finish ∧ C197.Register.Moves start finish :=
  ⟨C196.Register.command_encoded C196.Register.selected_ax n c tail s,
   C197.Register.command_encoded C197.Register.selected_ax n c tail s⟩

/-- Every finite command has the same proof-state interpretation as in 197.
    Consequently every conclusion is buildable exactly when it is buildable in 199. -/
theorem same_buildable_conclusions_199 (x : Nat) :
    (∃ w, C197.Builds x w) ↔ ∃ w, C200.Builds x w :=
  Counting197.same_buildable_conclusions_199 x

end Counting196
#print axioms Counting196.halts_iff_original_goal
#print axioms Counting196.halts_iff_197
#print axioms Counting196.halts_iff_199
#print axioms Counting196.same_buildable_conclusions_199

#print axioms Counting196.same_encoded_command
