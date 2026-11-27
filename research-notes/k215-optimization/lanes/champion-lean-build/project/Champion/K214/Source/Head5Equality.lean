module
public import Champion.K214.Source.Head5Prefix
public import PA196.Logic.Basic

/-!
Actual K214 source execution through the equality subterm of H5. This extends
the accepted first two macros by 56 literal rows: push, copy-D, cons, and three
increments. The source array and previously checked interval remain unchanged.
-/

@[expose] public section
namespace K214.Source
open M6.Source

theorem head5_equality_push_bound : AXPushParam.Bound Program.sites 1678 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_equality_copyD_bound : CopyToT.Bound Program.sites 4 1722 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_equality_unpair_bound : UnpairPartial.Bound Program.sites 1729 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_equality_pair_bound : AXPair.Bound Program.sites 1709 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_equality_times4_bound : AXTimes4.Bound Program.sites 1750 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_equality_inc0_bound :
    resolveAt Program.sites 1756 = some (.inc 1 (some 1757)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem head5_equality_inc1_bound :
    resolveAt Program.sites 1757 = some (.inc 1 (some 1758)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem head5_equality_inc2_bound :
    resolveAt Program.sites 1758 = some (.inc 1 (some 1759)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem head5_equality_push : AXMacro.Realizes Program.sites .push 1703 1722 :=
  AXMacro.push_realizes head5_equality_push_bound

theorem head5_equality_copyD : AXMacro.Realizes Program.sites .copyD 1722 1729 :=
  AXMacro.copyD_realizes head5_equality_copyD_bound

theorem head5_equality_cons : AXMacro.Realizes Program.sites .cons 1729 1756 :=
  AXMacro.cons_realizes head5_equality_unpair_bound head5_equality_pair_bound
    head5_equality_times4_bound

theorem head5_equality_inc0 : AXMacro.Realizes Program.sites .incT 1756 1757 :=
  AXMacro.inc_realizes head5_equality_inc0_bound

theorem head5_equality_inc1 : AXMacro.Realizes Program.sites .incT 1757 1758 :=
  AXMacro.inc_realizes head5_equality_inc1_bound

theorem head5_equality_inc2 : AXMacro.Realizes Program.sites .incT 1758 1759 :=
  AXMacro.inc_realizes head5_equality_inc2_bound

/-- The exact first eight macros of H5, each supplied by its primitive proof. -/
theorem head5_equality_plan :
    AXMacro.Plan Program.sites 1677 1759
      [.push, .copyH, .push, .copyD, .cons, .incT, .incT, .incT] :=
  .cons head5_push (.cons head5_copyH
    (.cons head5_equality_push (.cons head5_equality_copyD
      (.cons head5_equality_cons (.cons head5_equality_inc0
        (.cons head5_equality_inc1 (.cons head5_equality_inc2 (.nil 1759))))))))

/-- Equality code E(H,D), retaining the incoming top beneath it. -/
theorem head5_equality_steps (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n (AXMacro.configAt 1677 s bottom frame)
      (AXMacro.configAt 1759
        {s with t := PA196.Logic.weq s.h s.d, stack := s.t :: s.stack} bottom frame) := by
  have he : AXMacro.run
      [.push, .copyH, .push, .copyD, .cons, .incT, .incT, .incT] s =
      some {s with t := PA196.Logic.weq s.h s.d, stack := s.t :: s.stack} := by
    simp only [AXMacro.run, AXMacro.exec, Option.bind_some, AXCode.wim,
      Cantor.implication, PA196.Logic.weq, Nat.zero_add, Nat.add_assoc]
  exact AXMacro.Plan.sound head5_equality_plan s
    {s with t := PA196.Logic.weq s.h s.d, stack := s.t :: s.stack} he bottom frame

end K214.Source
