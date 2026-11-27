module
public import Champion.K214.Source.Program
public import M6.Source.AXMacroPlan
public import PA196.Source.Readers
public import PA196.Logic.Basic

/-!
The actual K214 AX entry through both operand readers, source rows 50 through
237. Reused macro and reader theorems are parameterized by the source array;
every required row binding is proved here against K214.Source.Program. The stream
encodes y before x. No theorem tied to the historical PA source is transported.
-/

@[expose] public section
namespace K214.Source
open M6.Source

/-- Exact first fourteen arithmetic operations of the accepted AX producer. -/
def axPreludeProgram : List AXMacro.Op :=
  [.push, .copyH, .push, .copyD, .cons, .incT, .incT, .readH,
   .push, .copyH, .push, .copyD, .cons, .readD]

theorem ax_prelude_push_50_bound : AXPushParam.Bound Program.sites 25 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_push_50 : AXMacro.Realizes Program.sites .push 50 69 :=
  AXMacro.push_realizes ax_prelude_push_50_bound

theorem ax_prelude_copyH_69_bound : CopyToT.Bound Program.sites 5 69 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_copyH_69 : AXMacro.Realizes Program.sites .copyH 69 76 :=
  AXMacro.copyH_realizes ax_prelude_copyH_69_bound

theorem ax_prelude_push_76_bound : AXPushParam.Bound Program.sites 51 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_push_76 : AXMacro.Realizes Program.sites .push 76 95 :=
  AXMacro.push_realizes ax_prelude_push_76_bound

theorem ax_prelude_copyD_95_bound : CopyToT.Bound Program.sites 4 95 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_copyD_95 : AXMacro.Realizes Program.sites .copyD 95 102 :=
  AXMacro.copyD_realizes ax_prelude_copyD_95_bound

theorem ax_prelude_cons_102_unpair_bound : UnpairPartial.Bound Program.sites 102 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_cons_102_pair_bound : AXPair.Bound Program.sites 82 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_cons_102_times4_bound : AXTimes4.Bound Program.sites 123 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_cons_102 : AXMacro.Realizes Program.sites .cons 102 129 :=
  AXMacro.cons_realizes ax_prelude_cons_102_unpair_bound ax_prelude_cons_102_pair_bound
    ax_prelude_cons_102_times4_bound

theorem ax_prelude_inc_129_bound :
    resolveAt Program.sites 129 = some (.inc 1 (some 130)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_inc_129 : AXMacro.Realizes Program.sites .incT 129 130 :=
  AXMacro.inc_realizes ax_prelude_inc_129_bound

theorem ax_prelude_inc_130_bound :
    resolveAt Program.sites 130 = some (.inc 1 (some 131)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_inc_130 : AXMacro.Realizes Program.sites .incT 130 131 :=
  AXMacro.inc_realizes ax_prelude_inc_130_bound

theorem ax_prelude_readH_131_bound : PA196.Source.Readers.Bound Program.sites (AXMacro.readerH 131) := by
  unfold PA196.Source.Readers.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_readH_131 : AXMacro.Realizes Program.sites .readH 131 145 :=
  PA196.Source.Readers.readH_realizes 131 ax_prelude_readH_131_bound

theorem ax_prelude_push_145_bound : AXPushParam.Bound Program.sites 120 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_push_145 : AXMacro.Realizes Program.sites .push 145 164 :=
  AXMacro.push_realizes ax_prelude_push_145_bound

theorem ax_prelude_copyH_164_bound : CopyToT.Bound Program.sites 5 164 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_copyH_164 : AXMacro.Realizes Program.sites .copyH 164 171 :=
  AXMacro.copyH_realizes ax_prelude_copyH_164_bound

theorem ax_prelude_push_171_bound : AXPushParam.Bound Program.sites 146 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_push_171 : AXMacro.Realizes Program.sites .push 171 190 :=
  AXMacro.push_realizes ax_prelude_push_171_bound

theorem ax_prelude_copyD_190_bound : CopyToT.Bound Program.sites 4 190 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_copyD_190 : AXMacro.Realizes Program.sites .copyD 190 197 :=
  AXMacro.copyD_realizes ax_prelude_copyD_190_bound

theorem ax_prelude_cons_197_unpair_bound : UnpairPartial.Bound Program.sites 197 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_cons_197_pair_bound : AXPair.Bound Program.sites 177 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_cons_197_times4_bound : AXTimes4.Bound Program.sites 218 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_cons_197 : AXMacro.Realizes Program.sites .cons 197 224 :=
  AXMacro.cons_realizes ax_prelude_cons_197_unpair_bound ax_prelude_cons_197_pair_bound
    ax_prelude_cons_197_times4_bound

theorem ax_prelude_readD_224_bound : PA196.Source.Readers.Bound Program.sites (AXMacro.readerD 224) := by
  unfold PA196.Source.Readers.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_prelude_readD_224 : AXMacro.Realizes Program.sites .readD 224 238 :=
  PA196.Source.Readers.readD_realizes 224 ax_prelude_readD_224_bound

/-- Every operation through both operand reads has an actual source proof. -/
theorem ax_prelude_plan : AXMacro.Plan Program.sites 50 238 axPreludeProgram := by
  apply AXMacro.Plan.cons ax_prelude_push_50
  apply AXMacro.Plan.cons ax_prelude_copyH_69
  apply AXMacro.Plan.cons ax_prelude_push_76
  apply AXMacro.Plan.cons ax_prelude_copyD_95
  apply AXMacro.Plan.cons ax_prelude_cons_102
  apply AXMacro.Plan.cons ax_prelude_inc_129
  apply AXMacro.Plan.cons ax_prelude_inc_130
  apply AXMacro.Plan.cons ax_prelude_readH_131
  apply AXMacro.Plan.cons ax_prelude_push_145
  apply AXMacro.Plan.cons ax_prelude_copyH_164
  apply AXMacro.Plan.cons ax_prelude_push_171
  apply AXMacro.Plan.cons ax_prelude_copyD_190
  apply AXMacro.Plan.cons ax_prelude_cons_197
  apply AXMacro.Plan.cons ax_prelude_readD_224
  exact .nil 238

/-- The y-before-x stream updates H and D and preserves the saved old values. -/
theorem ax_prelude_steps (t a d h y x tail bottom : Nat)
    (stack : List Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n
      (AXMacro.configAt 50 ⟨t, a, d, h, Cantor.pair y (Cantor.pair x tail), stack⟩ bottom frame)
      (AXMacro.configAt 238
        ⟨PA196.Logic.wim (h + y) d, a, d + x, h + y, tail,
          PA196.Logic.wal d h :: t :: stack⟩ bottom frame) := by
  have he : AXMacro.run axPreludeProgram
      ⟨t, a, d, h, Cantor.pair y (Cantor.pair x tail), stack⟩ =
      some ⟨PA196.Logic.wim (h + y) d, a, d + x, h + y, tail,
        PA196.Logic.wal d h :: t :: stack⟩ := by
    simp only [axPreludeProgram, AXMacro.run, AXMacro.exec, Option.bind_some,
      Cantor.decode_pair, AXCode.wim, Cantor.implication,
      PA196.Logic.wim, PA196.Logic.wal, Nat.zero_add, Nat.add_assoc]
  exact AXMacro.Plan.sound ax_prelude_plan _ _ he bottom frame

end K214.Source
