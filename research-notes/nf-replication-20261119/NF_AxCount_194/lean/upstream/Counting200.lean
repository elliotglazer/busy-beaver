module
public import P200End
public import C201Counting
@[expose] public section
namespace Counting200
open NF210
/-- On their literal blank tapes, the two binary tables have the same
    nonhalting, equivalently the same Counting-chart model, criterion. -/
theorem binary_iff_counting_chart :
    (¬ TM.Halts CS200.Table.machine CS200.Table.start) ↔
       ∃ M : Type, Nonempty (NF201.GroundChart.Chart M) :=
  P200.Physical.blank_countermodel.trans C201.ground_model_iff_chart

theorem halts_iff_reference :
    TM.Halts CS200.Table.machine CS200.Table.start ↔
    TM.Halts CS201.Table.machine CS201.Table.start := by
  classical
  simpa using not_congr (binary_iff_counting_chart.trans C201.binary_iff_counting_chart.symm)

/-- The numeral tested on the 200-state physical machine is precisely the
    original ten-row calculus's goal. This theorem also fixes the proof rule. -/
theorem halts_iff_original_goal :
    TM.Halts CS200.Table.machine CS200.Table.start ↔ C201.Deriv 3 := by
  have b := C200.Physical.blank_iff_signed_of_realizes P200.Physical.realizes
  have s := (C200.Register.bootstrap_halts_at C200.Register.advance_steps200).symm.trans
    C200.Register.signed_source_halts_iff_goal
  exact (b.trans s).trans (C200.deriv_iff_reference _)
end Counting200
#print axioms Counting200.binary_iff_counting_chart
#print axioms Counting200.halts_iff_reference
#print axioms Counting200.halts_iff_original_goal
