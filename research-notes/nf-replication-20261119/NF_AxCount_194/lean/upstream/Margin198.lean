module
public import C198Cold
public import C198Origin
@[expose] public section
namespace C198.Register
open NF192 NF192.Emitter NF192.Emitter.Registers
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def margin198 : Emitter.Config := ⟨132, mk9 0 0 0 2 0 0 0 1 0⟩
def first198 := Emitter.run frozen 101 origin

theorem frozen_steps198 : first198 = some margin198 := by
  have hp : first198.map Emitter.Config.pc = some margin198.pc := by decide +kernel
  have hr : ∀ i : Fin 9, first198.map (fun c => c.registers i) = some (margin198.registers i) := by
    decide +kernel
  cases h : first198 with
  | none => simp [h] at hp
  | some c =>
    rw [h] at hp
    have reg : c.registers = margin198.registers := by
      funext i
      simpa only [h,Option.map_some,Option.some.injEq] using hr i
    have pc : c.pc = margin198.pc := by simpa only [Option.map_some,Option.some.injEq] using hp
    apply congrArg some
    cases c with
    | mk p rs =>
      change p = 132 at pc
      change rs = _ at reg
      cases pc
      cases reg
      rfl

theorem advance_steps198 : bootstrapAdvance 101 (true,liftConfig origin) = (true,liftConfig margin198) :=
  frozen_run 101 frozen_steps198


theorem margin198_nonhalting_iff :
    (¬ BootstrapHalts (true,liftConfig margin198)) ↔ ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  (not_congr (bootstrap_halts_at advance_steps198)).symm.trans signed_register_countermodel
end C198.Register
#print axioms C198.Register.advance_steps198
#print axioms C198.Register.margin198_nonhalting_iff
