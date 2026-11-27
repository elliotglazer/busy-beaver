module
public import Champion.K214.Semantic.NumericEmitter
public import PA196.Commands.Store

/-!
Exact eight- and nine-Shift consumers of the K214 arithmetic AX output.
Only Shift commands use the inherited interpreter here. The separate primitive
K214 AX refinement must supply this literal store; the old PA AX branch is
never invoked. The saved top and raw Cantor stack are unrestricted.
-/

@[expose] public section
namespace K214.Numeric

open M6.Source.Cantor (pair)
open PA196.Commands (Command Store step run)
open PA196.Logic (wal rho8 head1 head2 head3 head4 head6 wex wn)

/-- The exact arithmetic store emitted by K214 AX, with its incoming top saved. -/
def nativeAxOutput (c x y : Nat) (s : Store) : Store :=
  ⟨gateValue (s.h + y) (s.d + x) c,
    (nativeHeads (s.d + x) (s.h + y) c s.d s.h ++ [s.t]).foldr pair s.w,
    0, 0⟩

private theorem shift_even_pair (t h a w d : Nat)
    (ht : t % 2 = 0) (hh : h % 2 = 0) :
    step .shift ⟨t, pair a w, d, h⟩ = some ⟨h, w, d, a⟩ :=
  PA196.Commands.shift_pair t h a w d (even_sum_ne_one t h ht hh)

/-- Eight Shifts expose the exact restricted head and generalization row. -/
theorem nativeAxOutput_shift8 (c x y : Nat) (s : Store) :
    run (List.replicate 8 Command.shift) (nativeAxOutput c x y s) =
      some ⟨rho8 (s.d + x) c (s.h + y) s.d,
        pair s.t s.w, 0, wal s.d s.h⟩ := by
  simp only [nativeAxOutput, nativeHeads, List.cons_append, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.replicate_succ, List.replicate_zero,
    run, shift_even_pair, gateValue_even, head6, nativeHead5, head4, head3,
    head2, head1, rho8, wex, wn, implication_even, universal_even,
    Nat.zero_mod, Option.bind_some]

/-- Nine Shifts restore the raw stack and expose any saved incoming top. -/
theorem nativeAxOutput_shift9 (c x y : Nat) (s : Store) :
    run (List.replicate 9 Command.shift) (nativeAxOutput c x y s) =
      some ⟨wal s.d s.h, s.w, 0, s.t⟩ := by
  have hword : List.replicate 9 Command.shift =
      List.replicate 8 Command.shift ++ [.shift] := rfl
  rw [hword, PA196.Commands.run_append, nativeAxOutput_shift8]
  simp only [Option.bind_some, run, shift_even_pair, rho8,
    implication_even, universal_even]

end K214.Numeric
