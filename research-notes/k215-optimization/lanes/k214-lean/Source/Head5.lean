module
public import Champion.K214.Source.Head5Equality
public import Champion.K214.Semantic.NativeHead5

/-!
The complete changed H5 emitter on the actual K214 source. The remaining eleven
macros are bound to all 149 literal source rows 1759 through 1907. The final
execution theorem consumes these proofs, the accepted eight-macro prefix, and
the checked arithmetic effect of the exact nineteen-operation program.
-/

@[expose] public section
namespace K214.Source
open M6.Source

theorem head5_push_1759_bound : AXPushParam.Bound Program.sites 1734 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_push_1759 : AXMacro.Realizes Program.sites .push 1759 1778 :=
  AXMacro.push_realizes head5_push_1759_bound

theorem head5_inc_1778_bound :
    resolveAt Program.sites 1778 = some (.inc 1 (some 1779)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem head5_inc_1778 : AXMacro.Realizes Program.sites .incT 1778 1779 :=
  AXMacro.inc_realizes head5_inc_1778_bound

theorem head5_cons_1779_unpair_bound : UnpairPartial.Bound Program.sites 1779 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_cons_1779_pair_bound : AXPair.Bound Program.sites 1759 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_cons_1779_times4_bound : AXTimes4.Bound Program.sites 1800 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_cons_1779 : AXMacro.Realizes Program.sites .cons 1779 1806 :=
  AXMacro.cons_realizes head5_cons_1779_unpair_bound head5_cons_1779_pair_bound
    head5_cons_1779_times4_bound

theorem head5_push_1806_bound : AXPushParam.Bound Program.sites 1781 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_push_1806 : AXMacro.Realizes Program.sites .push 1806 1825 :=
  AXMacro.push_realizes head5_push_1806_bound

theorem head5_copyH_1825_bound : CopyToT.Bound Program.sites 5 1825 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_copyH_1825 : AXMacro.Realizes Program.sites .copyH 1825 1832 :=
  AXMacro.copyH_realizes head5_copyH_1825_bound

theorem head5_cons_1832_unpair_bound : UnpairPartial.Bound Program.sites 1832 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_cons_1832_pair_bound : AXPair.Bound Program.sites 1812 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_cons_1832_times4_bound : AXTimes4.Bound Program.sites 1853 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_cons_1832 : AXMacro.Realizes Program.sites .cons 1832 1859 :=
  AXMacro.cons_realizes head5_cons_1832_unpair_bound head5_cons_1832_pair_bound
    head5_cons_1832_times4_bound

theorem head5_inc_1859_bound :
    resolveAt Program.sites 1859 = some (.inc 1 (some 1860)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem head5_inc_1859 : AXMacro.Realizes Program.sites .incT 1859 1860 :=
  AXMacro.inc_realizes head5_inc_1859_bound

theorem head5_inc_1860_bound :
    resolveAt Program.sites 1860 = some (.inc 1 (some 1861)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem head5_inc_1860 : AXMacro.Realizes Program.sites .incT 1860 1861 :=
  AXMacro.inc_realizes head5_inc_1860_bound

theorem head5_push_1861_bound : AXPushParam.Bound Program.sites 1836 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_push_1861 : AXMacro.Realizes Program.sites .push 1861 1880 :=
  AXMacro.push_realizes head5_push_1861_bound

theorem head5_inc_1880_bound :
    resolveAt Program.sites 1880 = some (.inc 1 (some 1881)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem head5_inc_1880 : AXMacro.Realizes Program.sites .incT 1880 1881 :=
  AXMacro.inc_realizes head5_inc_1880_bound

theorem head5_cons_1881_unpair_bound : UnpairPartial.Bound Program.sites 1881 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_cons_1881_pair_bound : AXPair.Bound Program.sites 1861 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_cons_1881_times4_bound : AXTimes4.Bound Program.sites 1902 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem head5_cons_1881 : AXMacro.Realizes Program.sites .cons 1881 1908 :=
  AXMacro.cons_realizes head5_cons_1881_unpair_bound head5_cons_1881_pair_bound
    head5_cons_1881_times4_bound

/-- The entire nineteen-operation plan, with every primitive interval proved. -/
theorem head5_plan :
    AXMacro.Plan Program.sites 1677 1908 K214.Numeric.nativeHead5Program := by
  apply AXMacro.Plan.cons head5_push
  apply AXMacro.Plan.cons head5_copyH
  apply AXMacro.Plan.cons head5_equality_push
  apply AXMacro.Plan.cons head5_equality_copyD
  apply AXMacro.Plan.cons head5_equality_cons
  apply AXMacro.Plan.cons head5_equality_inc0
  apply AXMacro.Plan.cons head5_equality_inc1
  apply AXMacro.Plan.cons head5_equality_inc2
  apply AXMacro.Plan.cons head5_push_1759
  apply AXMacro.Plan.cons head5_inc_1778
  apply AXMacro.Plan.cons head5_cons_1779
  apply AXMacro.Plan.cons head5_push_1806
  apply AXMacro.Plan.cons head5_copyH_1825
  apply AXMacro.Plan.cons head5_cons_1832
  apply AXMacro.Plan.cons head5_inc_1859
  apply AXMacro.Plan.cons head5_inc_1860
  apply AXMacro.Plan.cons head5_push_1861
  apply AXMacro.Plan.cons head5_inc_1880
  apply AXMacro.Plan.cons head5_cons_1881
  exact .nil 1908

/-- Full H5 source execution, with its exact changed head and preserved frame. -/
theorem head5_steps (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n (AXMacro.configAt 1677 s bottom frame)
      (AXMacro.configAt 1908
        {s with t := K214.Numeric.nativeHead5 s.d s.h, stack := s.t :: s.stack}
        bottom frame) :=
  AXMacro.Plan.sound head5_plan s
    {s with t := K214.Numeric.nativeHead5 s.d s.h, stack := s.t :: s.stack}
    (K214.Numeric.nativeHead5_effect s) bottom frame

end K214.Source
