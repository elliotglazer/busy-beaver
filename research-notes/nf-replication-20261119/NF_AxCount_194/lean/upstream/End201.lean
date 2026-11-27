module
public import C201PhysicalProtocol
public import Table201
public import Margin201
@[expose] public section
namespace CS201
open NF192 NF210 C201 C201.Physical C201.Register
def PhysicalRealization := Realizes Table.machine Table.start 48867 (true,Emitter.liftConfig margin201)
theorem blank_countermodel (h : PhysicalRealization) :
    (¬ TM.Halts Table.machine Table.start) ↔ ∃ r, RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  common_margin_statement advance_steps201 h
end CS201
#print axioms CS201.blank_countermodel
