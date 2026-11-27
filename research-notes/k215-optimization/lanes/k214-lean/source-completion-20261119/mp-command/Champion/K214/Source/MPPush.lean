module
public import M6.Source.AXPushParam
public import Champion.K214.Source.Program

/-! The first K214 MP push, bound to the actual 19 source rows. -/

@[expose] public section
namespace K214.Source.MPPush
open M6.Source

theorem bound : AXPushParam.Bound Program.sites 4233 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

/-- Save T on the raw stack and clear T,X,Y without changing the frame. -/
theorem push (t w : Nat) (f : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n
      ⟨.at 4258,AXPush.registers ⟨t,w,0,0,f⟩⟩
      ⟨.at 4277,AXPush.registers ⟨0,Cantor.pair t w,0,0,f⟩⟩ := by
  exact AXPushParam.push bound t w f

end K214.Source.MPPush
