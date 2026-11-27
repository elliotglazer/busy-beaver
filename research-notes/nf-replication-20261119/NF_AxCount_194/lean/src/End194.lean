module
public import C194PhysicalProtocol
public import Table194
public import Margin194
@[expose] public section
namespace CS194
open NF192 NF210 C194 C194.Physical C195.Register
def PhysicalRealization := Realizes Table.machine Table.start 57607 (true,Emitter.liftConfig margin194)
theorem blank_countermodel (h : PhysicalRealization) :
    (¬ TM.Halts Table.machine Table.start) ↔ ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  common_margin_statement advance_steps194 h
end CS194
#print axioms CS194.blank_countermodel
