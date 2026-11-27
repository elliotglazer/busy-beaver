module
public import Counting198Proofs
public import P198End
public import C201Counting
public import Counting199
@[expose] public section
namespace Counting198
open NF210
/-- On their literal blank tapes, the two binary tables have the same
    nonhalting, equivalently the same Counting-chart model, criterion. -/
theorem binary_iff_counting_chart :
    (¬ TM.Halts CS198.Table.machine CS198.Table.start) ↔
       ∃ M : Type, Nonempty (NF201.GroundChart.Chart M) :=
  P198.Physical.blank_countermodel.trans C201.ground_model_iff_chart

theorem halts_iff_reference :
    TM.Halts CS198.Table.machine CS198.Table.start ↔
    TM.Halts CS201.Table.machine CS201.Table.start := by
  classical
  simpa using not_congr (binary_iff_counting_chart.trans C201.binary_iff_counting_chart.symm)

/-- The numeral tested on the 198-state physical machine is precisely the
    original ten-row calculus's goal. This theorem also fixes the proof rule. -/
theorem halts_iff_original_goal :
    TM.Halts CS198.Table.machine CS198.Table.start ↔ C201.Deriv 3 := by
  have b := C198.Physical.blank_iff_signed_of_realizes P198.Physical.realizes
  have s := (C198.Register.bootstrap_halts_at C198.Register.advance_steps198).symm.trans
    C198.Register.signed_source_halts_iff_goal
  exact (b.trans s).trans (C200.deriv_iff_reference _)
/-- Agreement with the previous record on blank-tape halting. -/
theorem halts_iff_199 :
    TM.Halts CS198.Table.machine CS198.Table.start ↔
    TM.Halts CS199.Table.machine CS199.Table.start :=
  halts_iff_original_goal.trans Counting199.halts_iff_original_goal.symm

end Counting198
#print axioms Counting198.binary_iff_counting_chart
#print axioms Counting198.halts_iff_reference
#print axioms Counting198.halts_iff_original_goal
#print axioms Counting198.halts_iff_199
