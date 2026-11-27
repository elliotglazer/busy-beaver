module
public import C195ColdStartup
public import C195Register
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace C195.Register
open C195
open NF192 NF192.Numerical NF192.Emitter NF192.Emitter.Registers
open NF192.ProofSearch (pack)
theorem bootstrap_warm (n : Nat) (c : Source.Config) :
    bootstrapAdvance n (false,c) = (false,Raw.advance n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (Raw.step c)

theorem from_warm_zero_read :
    Moves (atFrame 10 (registers 0 0 startupProof)) (atFrame 0 (registers 0 0 (C195.step (.mp 0) startupProof))) := by
  exact command_encoded selected_ax 0 (.mp 0) 0 startupProof

def firstBoundaryProof : State := C195.step (.mp 0) startupProof

theorem firstBoundaryProof_sound : firstBoundaryProof.Sound :=
  step_sound _ _ startupProof_sound

theorem signed_startup_boundary :
    ∃ n, 0 < n ∧ bootstrapAdvance n (true,atFrame 40 ⟨0,0,0,2,0,0,0⟩) =
      (false,atFrame 0 (registers 0 0 firstBoundaryProof)) := by
  obtain ⟨n, hn, before⟩ := signed_startup
  obtain ⟨m, hm, afterRead⟩ := from_warm_zero_read
  change bootstrapAdvance n (true,atFrame 40 ⟨0,0,0,2,0,0,0⟩) =
    (false,atFrame 10 (registers 0 0 startupProof)) at before
  exact ⟨n+m, by omega, by rw [bootstrapAdvance_add,before,bootstrap_warm,afterRead]; rfl⟩

def BootstrapHalts (s : Bool × Source.Config) : Prop :=
  ∃ n, (bootstrapAdvance n s).2 = Source.Config.halted

theorem bootstrap_absorbing (b : Bool) (n : Nat) :
    bootstrapAdvance n (b,Source.Config.halted) = (b,Source.Config.halted) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have one : bootstrapStep (b,Source.Config.halted) = (b,Source.Config.halted) := by
        cases b <;> rfl
      rw [bootstrapAdvance,one,ih]

theorem bootstrap_halts_at {s t : Bool × Source.Config} {k : Nat}
    (h : bootstrapAdvance k s = t) : BootstrapHalts s ↔ BootstrapHalts t := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    rw [←h,←bootstrapAdvance_add,Nat.add_comm,bootstrapAdvance_add]
    obtain ⟨b,hs⟩ : ∃ b, bootstrapAdvance n s = (b,Source.Config.halted) :=
      ⟨(bootstrapAdvance n s).1, Prod.ext rfl hn⟩
    rw [hs,bootstrap_absorbing]
  · rintro ⟨n,hn⟩
    exact ⟨k+n,by rw [bootstrapAdvance_add,h,hn]⟩

theorem bootstrap_warm_halts (c : Source.Config) : BootstrapHalts (false,c) ↔
    ∃ n, Raw.advance n c = Source.Config.halted := by
  simp only [BootstrapHalts, bootstrap_warm]

/-- Starting at the actual first AX with the negative logical register. -/
theorem signed_source_halts_iff_goal :
    BootstrapHalts (true,atFrame 40 ⟨0,0,0,2,0,0,0⟩) ↔ C195.Deriv goal := by
  obtain ⟨_,_,h⟩ := signed_startup_boundary
  exact (bootstrap_halts_at h).trans ((bootstrap_warm_halts _).trans
    (literal_source_iff_goal 0 0 firstBoundaryProof firstBoundaryProof_sound))

#print axioms signed_source_halts_iff_goal
theorem signed_register_countermodel :
    (¬ BootstrapHalts (true, atFrame 40 ⟨0,0,0,2,0,0,0⟩)) ↔
      ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  (not_congr signed_source_halts_iff_goal).trans ((not_congr (C200.deriv_iff_reference _)).trans C201.not_deriv_iff_ground_model)


theorem signed_source_iff_counting_chart :
    (¬ BootstrapHalts (true, atFrame 40 ⟨0,0,0,2,0,0,0⟩)) ↔
      ∃ M : Type, Nonempty (NF201.GroundChart.Chart M) :=
  signed_register_countermodel.trans C201.ground_model_iff_chart

end C195.Register
#print axioms C195.Register.signed_source_iff_counting_chart
