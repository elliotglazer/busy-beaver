module
public import C201Model
public import P201End
@[expose] public section
namespace C201
theorem binary_iff_counting_chart :
    (¬ NF210.TM.Halts CS201.Table.machine CS201.Table.start) ↔
    ∃ M : Type, Nonempty (NF201.GroundChart.Chart M) :=
  P201.Physical.blank_countermodel.trans ground_model_iff_chart
end C201
#print axioms C201.binary_iff_counting_chart
