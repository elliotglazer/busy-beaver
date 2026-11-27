module
public import Champion.K214.Semantic.NumericShift
public section

#print axioms K214.Numeric.nativeAxOutput_shift8
#print axioms K214.Numeric.nativeAxOutput_shift9

example (c x y : Nat) (s : PA196.Commands.Store) :
    PA196.Commands.run (List.replicate 8 PA196.Commands.Command.shift)
      (K214.Numeric.nativeAxOutput c x y s) =
      some ⟨PA196.Logic.rho8 (s.d + x) c (s.h + y) s.d,
        M6.Source.Cantor.pair s.t s.w, 0, PA196.Logic.wal s.d s.h⟩ :=
  K214.Numeric.nativeAxOutput_shift8 c x y s

example (c x y : Nat) (s : PA196.Commands.Store) :
    PA196.Commands.run (List.replicate 9 PA196.Commands.Command.shift)
      (K214.Numeric.nativeAxOutput c x y s) =
      some ⟨PA196.Logic.wal s.d s.h, s.w, 0, s.t⟩ :=
  K214.Numeric.nativeAxOutput_shift9 c x y s
