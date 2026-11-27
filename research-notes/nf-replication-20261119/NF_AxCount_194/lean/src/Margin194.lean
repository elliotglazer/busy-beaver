module
public import C195Cold
public import C195Origin
@[expose] public section
namespace C195.Register
open NF192 NF192.Emitter NF192.Emitter.Registers
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def margin194 : Emitter.Config := ⟨118, mk9 0 0 0 2 0 0 0 1 0⟩
def first194 := Emitter.run frozen 98 origin

theorem frozen_steps194 : first194 = some margin194 := by
  have hp : first194.map Emitter.Config.pc = some margin194.pc := by decide +kernel
  have hr : ∀ i : Fin 9, first194.map (fun c => c.registers i) = some (margin194.registers i) := by
    decide +kernel
  cases h : first194 with
  | none => simp [h] at hp
  | some c =>
    rw [h] at hp
    have reg : c.registers = margin194.registers := by
      funext i
      simpa only [h,Option.map_some,Option.some.injEq] using hr i
    have pc : c.pc = margin194.pc := by simpa only [Option.map_some,Option.some.injEq] using hp
    apply congrArg some
    cases c with
    | mk p rs =>
      change p = 118 at pc
      change rs = _ at reg
      cases pc
      cases reg
      rfl

theorem advance_steps194 : bootstrapAdvance 98 (true,liftConfig origin) = (true,liftConfig margin194) :=
  frozen_run 98 frozen_steps194


theorem margin194_nonhalting_iff :
    (¬ BootstrapHalts (true,liftConfig margin194)) ↔ ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  (not_congr (bootstrap_halts_at advance_steps194)).symm.trans signed_register_countermodel
end C195.Register
#print axioms C195.Register.advance_steps194
#print axioms C195.Register.margin194_nonhalting_iff
