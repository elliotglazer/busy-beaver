module
public import M6.Source.Determinism
public import Champion.K214.Source.Program

/-!
The exact K214 MP equality guard at source ordinals 4311 through 4323.
The finite comparison proof is adapted from PA196.Source.MPGuard, with every
instruction rebound to K214.Source.Program and both exits stated explicitly.
This review helper has not been compiled. It imports no frozen endpoint or
registered endpoint provider and assumes no command-correctness theorem.
-/

@[expose] public section

namespace K214.Source.MPGuard
open M6.Source

def registers (t h x : Nat) (f : Registers) : Registers := fun r =>
  if r = 1 then t else if r = 5 then h else if r = 6 then x else f r

def config (pc t h x : Nat) (f : Registers) : Configuration :=
  ⟨.at pc,registers t h x f⟩
private theorem write_t (t h x z : Nat) (f : Registers) :
    write (registers t h x f) 1 z = registers z h x f := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;>
    simp_all [registers,write]
private theorem write_h (t h x z : Nat) (f : Registers) :
    write (registers t h x f) 5 z = registers t z x f := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;>
    simp_all [registers,write]
private theorem write_x (t h x z : Nat) (f : Registers) :
    write (registers t h x f) 6 z = registers t h z f := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;>
    simp_all [registers,write]
private theorem row_4311 : resolveAt Program.sites 4311 = some (.dec 1 (some 4314) (some 4312)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4311 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4311 t h x f) = if t = 0 then config 4314 t h x f else config 4312 (t-1) h x f := by
  rw [config,step_of_resolved row_4311]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4312 : resolveAt Program.sites 4312 = some (.inc 6 (some 4313)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4312 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4312 t h x f) = config 4313 t h (x+1) f := by
  rw [config,step_of_resolved row_4312]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4313 : resolveAt Program.sites 4313 = some (.jump (some 4311)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4313 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4313 t h x f) = config 4311 t h x f := by
  rw [config,step_of_resolved row_4313]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4314 : resolveAt Program.sites 4314 = some (.dec 5 (some 4318) (some 4315)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4314 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4314 t h x f) = if h = 0 then config 4318 t h x f else config 4315 t (h-1) x f := by
  rw [config,step_of_resolved row_4314]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4315 : resolveAt Program.sites 4315 = some (.dec 6 (some 4317) (some 4316)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4315 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4315 t h x f) = if x = 0 then config 4317 t h x f else config 4316 t h (x-1) f := by
  rw [config,step_of_resolved row_4315]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4316 : resolveAt Program.sites 4316 = some (.jump (some 4314)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4316 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4316 t h x f) = config 4314 t h x f := by
  rw [config,step_of_resolved row_4316]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4317 : resolveAt Program.sites 4317 = some (.jump (some 4319)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4317 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4317 t h x f) = config 4319 t h x f := by
  rw [config,step_of_resolved row_4317]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4318 : resolveAt Program.sites 4318 = some (.dec 6 (some 4324) (some 4319)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4318 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4318 t h x f) = if x = 0 then config 4324 t h x f else config 4319 t h (x-1) f := by
  rw [config,step_of_resolved row_4318]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4319 : resolveAt Program.sites 4319 = some (.dec 5 (some 4321) (some 4320)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4319 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4319 t h x f) = if h = 0 then config 4321 t h x f else config 4320 t (h-1) x f := by
  rw [config,step_of_resolved row_4319]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4320 : resolveAt Program.sites 4320 = some (.jump (some 4319)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4320 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4320 t h x f) = config 4319 t h x f := by
  rw [config,step_of_resolved row_4320]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4321 : resolveAt Program.sites 4321 = some (.dec 6 (some 4323) (some 4322)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4321 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4321 t h x f) = if x = 0 then config 4323 t h x f else config 4322 t h (x-1) f := by
  rw [config,step_of_resolved row_4321]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4322 : resolveAt Program.sites 4322 = some (.jump (some 4319)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4322 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4322 t h x f) = config 4319 t h x f := by
  rw [config,step_of_resolved row_4322]
  simp [execute,destination,config,write_t,write_h,write_x,registers]
private theorem row_4323 : resolveAt Program.sites 4323 = some (.jump (some 4350)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4323 (t h x : Nat) (f : Registers) :
    step Program.sites (config 4323 t h x f) = config 4350 t h x f := by
  rw [config,step_of_resolved row_4323]
  simp [execute,destination,config,write_t,write_h,write_x,registers]

theorem drain_t (t h x : Nat) (f : Registers) :
    Steps Program.sites (3*t+1) (config 4311 t h x f)
      (config 4314 0 h (x+t) f) := by
  induction t generalizing x with
  | zero =>
    apply Steps.cons
    rw [step_4311]
    simp only [↓reduceIte,Nat.add_zero]
    exact Steps.refl _
  | succ t ih =>
    have hn : 3*(t+1)+1 = (3*t+1)+1+1+1 := by omega
    rw [hn]
    apply Steps.cons
    rw [step_4311]
    simp only [Nat.add_eq_zero_iff,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    apply Steps.cons
    rw [step_4312]
    apply Steps.cons
    rw [step_4313]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (x+1)

theorem drain_h (t h x : Nat) (f : Registers) :
    Steps Program.sites (2*h+1) (config 4319 t h x f) (config 4321 t 0 x f) := by
  induction h with
  | zero =>
    apply Steps.cons
    rw [step_4319]
    simp only [↓reduceIte]
    exact Steps.refl _
  | succ h ih =>
    have hn : 2*(h+1)+1 = (2*h+1)+1+1 := by omega
    rw [hn]
    apply Steps.cons
    rw [step_4319]
    simp only [Nat.add_eq_zero_iff,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    apply Steps.cons
    rw [step_4320]
    exact ih

theorem drain_x (t x : Nat) (f : Registers) :
    Steps Program.sites (3*x+2) (config 4321 t 0 x f) (config 4350 t 0 0 f) := by
  induction x with
  | zero =>
    apply Steps.cons
    rw [step_4321]
    simp only [↓reduceIte]
    apply Steps.cons
    rw [step_4323]
    exact Steps.refl _
  | succ x ih =>
    have hn : 3*(x+1)+2 = (3*x+2)+1+1+1 := by omega
    rw [hn]
    apply Steps.cons
    rw [step_4321]
    simp only [Nat.add_eq_zero_iff,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    apply Steps.cons
    rw [step_4322]
    apply Steps.cons
    rw [step_4319]
    simp only [↓reduceIte]
    exact ih

theorem cleanup (t h x : Nat) (f : Registers) :
    Steps Program.sites (2*h+3*x+3) (config 4319 t h x f) (config 4350 t 0 0 f) := by
  have hn : 2*h+3*x+3 = (2*h+1)+(3*x+2) := by omega
  rw [hn]
  exact (drain_h t h x f).append (drain_x t x f)

theorem compare (t h x : Nat) (f : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n (config 4314 t h x f)
      (config (if h = x then 4324 else 4350) t 0 0 f) := by
  induction h generalizing x with
  | zero =>
    cases x with
    | zero =>
      refine ⟨2,by omega,?_⟩
      apply Steps.cons
      rw [step_4314]
      simp only [↓reduceIte]
      apply Steps.cons
      rw [step_4318]
      simp only [↓reduceIte]
      exact Steps.refl _
    | succ x =>
      refine ⟨(3*x+3)+1+1,by omega,?_⟩
      apply Steps.cons
      rw [step_4314]
      simp only [↓reduceIte,Nat.zero_ne_add_one]
      apply Steps.cons
      rw [step_4318]
      simp only [Nat.add_eq_zero_iff,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      simpa only [Nat.mul_zero,Nat.zero_add] using cleanup t 0 x f
  | succ h ih =>
    cases x with
    | zero =>
      refine ⟨(2*h+3)+1+1+1,by omega,?_⟩
      apply Steps.cons
      rw [step_4314]
      simp only [Nat.add_eq_zero_iff,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      apply Steps.cons
      rw [step_4315]
      simp only [↓reduceIte]
      apply Steps.cons
      rw [step_4317]
      simpa only [Nat.mul_zero,Nat.add_zero] using cleanup t h 0 f
    | succ x =>
      obtain ⟨n,hn,hs⟩ := ih x
      refine ⟨n+1+1+1,by omega,?_⟩
      apply Steps.cons
      rw [step_4314]
      simp only [Nat.add_eq_zero_iff,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.add_right_cancel_iff]
      apply Steps.cons
      rw [step_4315]
      simp only [Nat.add_eq_zero_iff,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      apply Steps.cons
      rw [step_4316]
      exact hs

/-- The actual MP equality guard clears T,H,X on both paths, retaining the
entire unrelated frame; equality alone reaches the success push at4324. -/
theorem guard (t h : Nat) (f : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n (config 4311 t h 0 f)
      (config (if t = h then 4324 else 4350) 0 0 0 f) := by
  obtain ⟨n,hn,hs⟩ := compare 0 h t f
  have a := drain_t t h 0 f
  simp only [Nat.zero_add] at a
  refine ⟨3*t+1+n,by omega,?_⟩
  simpa only [eq_comm] using a.append hs

end K214.Source.MPGuard
