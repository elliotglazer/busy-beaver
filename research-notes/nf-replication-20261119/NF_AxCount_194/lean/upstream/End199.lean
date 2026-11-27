module
public import C200PhysicalProtocol
public import Table199
public import Margin200
@[expose] public section
namespace CS199
open NF192 NF210 C200 C200.Physical C200.Register
def PhysicalRealization := Realizes Table.machine Table.start 58899 (true,Emitter.liftConfig margin200)
theorem blank_countermodel (h : PhysicalRealization) :
    (¬ TM.Halts Table.machine Table.start) ↔ ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  common_margin_statement advance_steps200 h
end CS199
#print axioms CS199.blank_countermodel
