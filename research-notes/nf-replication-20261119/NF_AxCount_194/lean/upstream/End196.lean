module
public import C196PhysicalProtocol
public import Table196
public import Margin196
@[expose] public section
namespace CS196
open NF192 NF210 C196 C196.Physical C196.Register
def PhysicalRealization := Realizes Table.machine Table.start 58267 (true,Emitter.liftConfig margin196)
theorem blank_countermodel (h : PhysicalRealization) :
    (¬ TM.Halts Table.machine Table.start) ↔ ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  common_margin_statement advance_steps196 h
end CS196
#print axioms CS196.blank_countermodel
