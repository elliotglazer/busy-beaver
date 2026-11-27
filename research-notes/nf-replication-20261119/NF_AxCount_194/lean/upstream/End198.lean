module
public import C198PhysicalProtocol
public import Table198
public import Margin198
@[expose] public section
namespace CS198
open NF192 NF210 C198 C198.Physical C198.Register
def PhysicalRealization := Realizes Table.machine Table.start 59207 (true,Emitter.liftConfig margin198)
theorem blank_countermodel (h : PhysicalRealization) :
    (¬ TM.Halts Table.machine Table.start) ↔ ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  common_margin_statement advance_steps198 h
end CS198
#print axioms CS198.blank_countermodel
