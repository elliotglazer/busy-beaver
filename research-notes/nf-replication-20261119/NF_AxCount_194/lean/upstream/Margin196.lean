module
public import C196Cold
public import C196Origin
@[expose] public section
namespace C196.Register
open NF192 NF192.Emitter NF192.Emitter.Registers
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def margin196 : Emitter.Config := ⟨118, mk9 0 0 0 2 0 0 0 1 0⟩
def first196 := Emitter.run frozen 98 origin

theorem frozen_steps196 : first196 = some margin196 := by
  have hp : first196.map Emitter.Config.pc = some margin196.pc := by decide +kernel
  have hr : ∀ i : Fin 9, first196.map (fun c => c.registers i) = some (margin196.registers i) := by
    decide +kernel
  cases h : first196 with
  | none => simp [h] at hp
  | some c =>
    rw [h] at hp
    have reg : c.registers = margin196.registers := by
      funext i
      simpa only [h,Option.map_some,Option.some.injEq] using hr i
    have pc : c.pc = margin196.pc := by simpa only [Option.map_some,Option.some.injEq] using hp
    apply congrArg some
    cases c with
    | mk p rs =>
      change p = 118 at pc
      change rs = _ at reg
      cases pc
      cases reg
      rfl

theorem advance_steps196 : bootstrapAdvance 98 (true,liftConfig origin) = (true,liftConfig margin196) :=
  frozen_run 98 frozen_steps196


theorem margin196_nonhalting_iff :
    (¬ BootstrapHalts (true,liftConfig margin196)) ↔ ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  (not_congr (bootstrap_halts_at advance_steps196)).symm.trans signed_register_countermodel
end C196.Register
#print axioms C196.Register.advance_steps196
#print axioms C196.Register.margin196_nonhalting_iff
