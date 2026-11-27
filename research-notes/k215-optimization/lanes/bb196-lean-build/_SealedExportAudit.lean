module
public import NoUpperBound
public import NoValue
public import TrueValueIndependent
public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic
namespace WeakArithmeticBB196

example (k : Nat) :
    theory ⊬ BusyBeaver196.upperBoundSentence k := WeakArithmeticBB196.no_upper_bound k
#print axioms WeakArithmeticBB196.no_upper_bound

example (k : Nat) :
    theory ⊬ BusyBeaver196.valueSentence k := WeakArithmeticBB196.no_value k
#print axioms WeakArithmeticBB196.no_value

example :
    ∃ k : Nat,
      (Nat↓[ℒₒᵣ] ⊧ BusyBeaver196.valueSentence k) ∧
      (theory ⊬ BusyBeaver196.valueSentence k) ∧
      (theory ⊬ ∼BusyBeaver196.valueSentence k) := WeakArithmeticBB196.true_value_independent
#print axioms WeakArithmeticBB196.true_value_independent

end WeakArithmeticBB196
