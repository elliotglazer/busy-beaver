module
public import C201Cold
public import C201Origin
@[expose] public section
namespace C201.Register
open NF192 NF192.Emitter NF192.Emitter.Registers
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def margin201 : Emitter.Config := ⟨121, mk9 0 0 0 2 0 0 0 1 0⟩
def first201 := Emitter.run frozen 80 origin

theorem frozen_steps201 : first201 = some margin201 := by
  have hp : first201.map Emitter.Config.pc = some margin201.pc := by decide +kernel
  have hr : ∀ i : Fin 9, first201.map (fun c => c.registers i) = some (margin201.registers i) := by
    decide +kernel
  cases h : first201 with
  | none => simp [h] at hp
  | some c =>
    rw [h] at hp
    have reg : c.registers = margin201.registers := by
      funext i
      simpa only [h,Option.map_some,Option.some.injEq] using hr i
    have pc : c.pc = margin201.pc := by simpa only [Option.map_some,Option.some.injEq] using hp
    apply congrArg some
    cases c with
    | mk p rs =>
      change p = 121 at pc
      change rs = _ at reg
      cases pc
      cases reg
      rfl

theorem advance_steps201 : bootstrapAdvance 80 (true,liftConfig origin) = (true,liftConfig margin201) :=
  frozen_run 80 frozen_steps201


theorem margin201_nonhalting_iff :
    (¬ BootstrapHalts (true,liftConfig margin201)) ↔ ∃ r, RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  (not_congr (bootstrap_halts_at advance_steps201)).symm.trans signed_register_countermodel
end C201.Register
#print axioms C201.Register.advance_steps201
#print axioms C201.Register.margin201_nonhalting_iff
