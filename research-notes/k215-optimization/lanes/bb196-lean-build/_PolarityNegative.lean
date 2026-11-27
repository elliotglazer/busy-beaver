module
public import NoUpperBound
public import NoValue
public import TrueValueIndependent
public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic
namespace WeakArithmeticBB196

example (k : Nat) :
    theory ⊢ BusyBeaver196.upperBoundSentence k :=
  WeakArithmeticBB196.no_upper_bound k

end WeakArithmeticBB196
