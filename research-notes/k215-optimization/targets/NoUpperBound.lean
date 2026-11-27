module
public import _OmegaProbe
public import DefinitionsProposal
public import EndpointProvider
public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic

namespace WeakArithmeticBB196

theorem no_upper_bound (k : Nat) :
    theory ⊬ BusyBeaver196.upperBoundSentence k := by
  exact Provider.no_upper_bound k

end WeakArithmeticBB196
