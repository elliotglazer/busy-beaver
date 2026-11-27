module
public import C197Cold
public import C197Origin
@[expose] public section
namespace C197.Register
open NF192 NF192.Emitter NF192.Emitter.Registers
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def margin197 : Emitter.Config := ⟨132, mk9 0 0 0 2 0 0 0 1 0⟩
def first197 := Emitter.run frozen 101 origin

theorem frozen_steps197 : first197 = some margin197 := by
  have hp : first197.map Emitter.Config.pc = some margin197.pc := by decide +kernel
  have hr : ∀ i : Fin 9, first197.map (fun c => c.registers i) = some (margin197.registers i) := by
    decide +kernel
  cases h : first197 with
  | none => simp [h] at hp
  | some c =>
    rw [h] at hp
    have reg : c.registers = margin197.registers := by
      funext i
      simpa only [h,Option.map_some,Option.some.injEq] using hr i
    have pc : c.pc = margin197.pc := by simpa only [Option.map_some,Option.some.injEq] using hp
    apply congrArg some
    cases c with
    | mk p rs =>
      change p = 132 at pc
      change rs = _ at reg
      cases pc
      cases reg
      rfl

theorem advance_steps197 : bootstrapAdvance 101 (true,liftConfig origin) = (true,liftConfig margin197) :=
  frozen_run 101 frozen_steps197


theorem margin197_nonhalting_iff :
    (¬ BootstrapHalts (true,liftConfig margin197)) ↔ ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  (not_congr (bootstrap_halts_at advance_steps197)).symm.trans signed_register_countermodel
end C197.Register
#print axioms C197.Register.advance_steps197
#print axioms C197.Register.margin197_nonhalting_iff
