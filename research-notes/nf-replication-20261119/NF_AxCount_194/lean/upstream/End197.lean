module
public import C197PhysicalProtocol
public import Table197
public import Margin197
@[expose] public section
namespace CS197
open NF192 NF210 C197 C197.Physical C197.Register
def PhysicalRealization := Realizes Table.machine Table.start 59493 (true,Emitter.liftConfig margin197)
theorem blank_countermodel (h : PhysicalRealization) :
    (¬ TM.Halts Table.machine Table.start) ↔ ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  common_margin_statement advance_steps197 h
end CS197
#print axioms CS197.blank_countermodel
