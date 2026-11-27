module
public import M6.Source.AXCons
public import Champion.K214.Source.Program

/-! The K214 MP pop, pair construction and multiplication by four. -/

@[expose] public section
namespace K214.Source.MPCons
open M6.Source

theorem pop_bound : UnpairPartial.Bound Program.sites 4284 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem pair_bound : AXPair.Bound Program.sites 4264 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem times_bound : AXTimes4.Bound Program.sites 4305 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

/-- Pop the antecedent and form its implication to T, preserving the frame. -/
theorem cons (t w : Nat) (f : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n
      ⟨.at 4284,AXPush.registers ⟨t,w,0,0,f⟩⟩
      ⟨.at 4311,AXPush.registers
        ⟨AXCode.wim (Cantor.decode w).1 t,(Cantor.decode w).2,0,0,f⟩⟩ :=
  AXCons.cons pop_bound pair_bound times_bound t w f

end K214.Source.MPCons
