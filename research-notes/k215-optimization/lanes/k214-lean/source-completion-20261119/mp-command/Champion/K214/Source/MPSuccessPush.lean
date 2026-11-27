module
public import M6.Source.AXPushParam
public import Champion.K214.Source.Program

/-! The exact K214 MP success push at source ordinals 4324 through 4342. -/

@[expose] public section
namespace K214.Source.MPSuccessPush
open M6.Source

theorem bound : AXPushParam.Bound Program.sites 4299 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

/-- The success branch uses this with T=0, preserving the full other frame. -/
theorem push (t w : Nat) (f : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n
      ⟨.at 4324,AXPush.registers ⟨t,w,0,0,f⟩⟩
      ⟨.at 4343,AXPush.registers ⟨0,Cantor.pair t w,0,0,f⟩⟩ := by
  exact AXPushParam.push bound t w f

end K214.Source.MPSuccessPush
