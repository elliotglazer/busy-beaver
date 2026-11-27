module
public import Champion.K214.Source.Program
public import M6.Source.AXMacroPlan

/-!
The first two macros of the actual K214 H5 emitter. All 26 resolved source rows
are checked on the complete accepted array. The resulting execution preserves
all arbitrary macro registers and the raw stack tail, with clean scratch as
specified by AXMacro.configAt. No primitive execution or Plan is assumed.
-/

@[expose] public section
namespace K214.Source
open M6.Source

/-- Actual K214 push rows 1677 through 1695, including their resolved jumps. -/
theorem head5_push_bound : AXPushParam.Bound Program.sites 1652 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

/-- Actual K214 copy-H rows 1696 through 1702. -/
theorem head5_copyH_bound : CopyToT.Bound Program.sites 5 1696 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_push : AXMacro.Realizes Program.sites .push 1677 1696 :=
  AXMacro.push_realizes head5_push_bound

theorem head5_copyH : AXMacro.Realizes Program.sites .copyH 1696 1703 :=
  AXMacro.copyH_realizes head5_copyH_bound

/-- Both macros carry concrete source proofs; the complete H5 suffix is separate. -/
theorem head5_prefix_plan :
    AXMacro.Plan Program.sites 1677 1703 [.push, .copyH] :=
  .cons head5_push (.cons head5_copyH (.nil 1703))

/-- Unconditional primitive execution for every macro store, tail and frame. -/
theorem head5_prefix_steps (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n (AXMacro.configAt 1677 s bottom frame)
      (AXMacro.configAt 1703 {s with t := s.h, stack := s.t :: s.stack} bottom frame) := by
  have he : AXMacro.run [.push, .copyH] s =
      some {s with t := s.h, stack := s.t :: s.stack} := by
    simp only [AXMacro.run, AXMacro.exec, Option.bind_some, Nat.zero_add]
  exact AXMacro.Plan.sound head5_prefix_plan s
    {s with t := s.h, stack := s.t :: s.stack} he bottom frame

end K214.Source
