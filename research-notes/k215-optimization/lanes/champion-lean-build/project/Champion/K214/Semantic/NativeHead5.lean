module
public import Champion.K214.Semantic.NumericEmitter
public import M6.Source.AXMacro

/-!
The actual nineteen AX arithmetic operations at K214 source ordinals1677–1908.
They emit the changed fifth head while preserving every input register and
saving the unrestricted incoming top. This is an AXMacro execution theorem;
the primitive row binding to the accepted source array remains separate.
-/

@[expose] public section
namespace K214.Numeric

/-- Exact operation sequence of the accepted H5 segment, in execution order. -/
def nativeHead5Program : List M6.Source.AXMacro.Op :=
  [.push, .copyH, .push, .copyD, .cons, .incT, .incT, .incT,
   .push, .incT, .cons, .push, .copyH, .cons, .incT, .incT,
   .push, .incT, .cons]

theorem nativeHead5Program_length : nativeHead5Program.length = 19 := rfl

/-- Exact H5 arithmetic execution, with no assumptions on registers or stack. -/
theorem nativeHead5_effect (s : M6.Source.AXMacro.Store) :
    M6.Source.AXMacro.run nativeHead5Program s =
      some {s with t := nativeHead5 s.d s.h, stack := s.t :: s.stack} := by
  simp only [nativeHead5Program, M6.Source.AXMacro.run, M6.Source.AXMacro.exec,
    Option.bind_some, M6.Source.AXCode.wim, M6.Source.Cantor.implication,
    nativeHead5, PA196.Logic.wex, PA196.Logic.wn, PA196.Logic.wal,
    PA196.Logic.weq, PA196.Logic.wim, Nat.zero_add, Nat.add_assoc]

end K214.Numeric
