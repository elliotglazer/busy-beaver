module
public import C200Cold
public import C200Origin
@[expose] public section
namespace C200.Register
open NF192 NF192.Emitter NF192.Emitter.Registers
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def margin200 : Emitter.Config := ⟨132, mk9 0 0 0 2 0 0 0 1 0⟩
def first200 := Emitter.run frozen 101 origin

theorem frozen_steps200 : first200 = some margin200 := by
  have hp : first200.map Emitter.Config.pc = some margin200.pc := by decide +kernel
  have hr : ∀ i : Fin 9, first200.map (fun c => c.registers i) = some (margin200.registers i) := by
    decide +kernel
  cases h : first200 with
  | none => simp [h] at hp
  | some c =>
    rw [h] at hp
    have reg : c.registers = margin200.registers := by
      funext i
      simpa only [h,Option.map_some,Option.some.injEq] using hr i
    have pc : c.pc = margin200.pc := by simpa only [Option.map_some,Option.some.injEq] using hp
    apply congrArg some
    cases c with
    | mk p rs =>
      change p = 132 at pc
      change rs = _ at reg
      cases pc
      cases reg
      rfl

theorem advance_steps200 : bootstrapAdvance 101 (true,liftConfig origin) = (true,liftConfig margin200) :=
  frozen_run 101 frozen_steps200


theorem margin200_nonhalting_iff :
    (¬ BootstrapHalts (true,liftConfig margin200)) ↔ ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  (not_congr (bootstrap_halts_at advance_steps200)).symm.trans signed_register_countermodel
end C200.Register
#print axioms C200.Register.advance_steps200
#print axioms C200.Register.margin200_nonhalting_iff
