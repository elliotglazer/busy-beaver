module
public import Counting197Proofs
public import P197End
public import C201Counting
public import Counting198
@[expose] public section
namespace Counting197
open NF210
/-- On their literal blank tapes, the two binary tables have the same
    nonhalting, equivalently the same Counting-chart model, criterion. -/
theorem binary_iff_counting_chart :
    (¬ TM.Halts CS197.Table.machine CS197.Table.start) ↔
       ∃ M : Type, Nonempty (NF201.GroundChart.Chart M) :=
  P197.Physical.blank_countermodel.trans C201.ground_model_iff_chart

theorem halts_iff_reference :
    TM.Halts CS197.Table.machine CS197.Table.start ↔
    TM.Halts CS201.Table.machine CS201.Table.start := by
  classical
  simpa using not_congr (binary_iff_counting_chart.trans C201.binary_iff_counting_chart.symm)

/-- The numeral tested on the 197-state physical machine is precisely the
    original ten-row calculus's goal. This theorem also fixes the proof rule. -/
theorem halts_iff_original_goal :
    TM.Halts CS197.Table.machine CS197.Table.start ↔ C201.Deriv 3 := by
  have b := C197.Physical.blank_iff_signed_of_realizes P197.Physical.realizes
  have s := (C197.Register.bootstrap_halts_at C197.Register.advance_steps197).symm.trans
    C197.Register.signed_source_halts_iff_goal
  exact (b.trans s).trans (C200.deriv_iff_reference _)
/-- Agreement with the previous record on blank-tape halting. -/
theorem halts_iff_198 :
    TM.Halts CS197.Table.machine CS197.Table.start ↔
    TM.Halts CS198.Table.machine CS198.Table.start :=
  halts_iff_original_goal.trans Counting198.halts_iff_original_goal.symm

theorem halts_iff_199 :
    TM.Halts CS197.Table.machine CS197.Table.start ↔
    TM.Halts CS199.Table.machine CS199.Table.start :=
  halts_iff_198.trans Counting198.halts_iff_199

end Counting197
#print axioms Counting197.binary_iff_counting_chart
#print axioms Counting197.halts_iff_reference
#print axioms Counting197.halts_iff_original_goal
#print axioms Counting197.halts_iff_198

#print axioms Counting197.halts_iff_199
