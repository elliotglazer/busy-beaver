module
public import Champion.K214.Source.AXCommand
public import M6.Source.S36Drain
public import M6.Source.NonexitCycle

/-!
Complete K214 Shift command on the actual source. The drain and its extra jump
are relocated to 4351 through 4362; the shared guard and total raw-stack decoder
remain at 0 through 24. The halting and normal branches are both included, with
the carried counter, D register, stack and stream preserved as appropriate.
-/

@[expose] public section

namespace K214.Source
open M6.Source

/-- The resolved ten instructions at source ordinals 4351 through 4360. -/
def s36Expected : Array Instruction := #[
  .dec 1 (some 4354) (some 4352),
  .inc 6 (some 4353),
  .jump (some 4351),
  .dec 5 (some 4358) (some 4355),
  .inc 1 (some 4356),
  .inc 6 (some 4357),
  .jump (some 4354),
  .dec 6 (some 4361) (some 4359),
  .inc 5 (some 4360),
  .jump (some 4358)
]

theorem s36_resolved_fragment :
    (List.range 10).map (fun j => resolveAt Program.sites (4351 + j)) =
      s36Expected.toList.map some := by
  simp only [Program.resolve_tree]
  decide +kernel

/-- Individual instruction access follows from the single checked window. -/
theorem s36_resolved_at (j : Fin 10) :
    resolveAt Program.sites (4351 + j.val) = some s36Expected[j.val] := by
  have h := congrArg (fun xs => xs[j.val]?) s36_resolved_fragment
  have hj : j.val < s36Expected.size := j.isLt
  simpa only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some,
    Array.getElem?_toList, Array.getElem?_eq_getElem hj, Option.some.injEq] using h


end K214.Source

namespace K214.Source.S36Lift
open M6.Source

abbrev LocalStore := S36Drain.Store Registers
abbrev LocalConfig := S36Drain.Config Registers

def registers (s : LocalStore) : Registers := fun r =>
  if r = 1 then s.t else if r = 5 then s.h else if r = 6 then s.x else s.frame r

def embed (c : LocalConfig) : Configuration :=
  ⟨.at (4351 + c.pc), registers c.store⟩

private theorem pc_cases {pc : Nat} (h : pc < 10) :
    pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨
    pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 := by omega

private theorem write_t (s : LocalStore) (v : Nat) :
    write (registers s) 1 v = registers { s with t := v } := by
  funext r
  by_cases h1 : r = 1 <;> simp [write, registers, h1]

private theorem write_h (s : LocalStore) (v : Nat) :
    write (registers s) 5 v = registers { s with h := v } := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h5 : r = 5 <;>
    simp_all [write, registers]

private theorem write_x (s : LocalStore) (v : Nat) :
    write (registers s) 6 v = registers { s with x := v } := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;>
    simp_all [write, registers]

@[simp] theorem registers_t (s : LocalStore) : registers s 1 = s.t := by simp [registers]
@[simp] theorem registers_h (s : LocalStore) : registers s 5 = s.h := by simp [registers]
@[simp] theorem registers_x (s : LocalStore) : registers s 6 = s.x := by simp [registers]

/-- Every primitive transition of the local fragment is an actual transition
of the literal full source, for arbitrary values of all nine registers. -/
theorem step_commutes (c : LocalConfig) (hpc : c.pc < 10) :
    step Program.sites (embed c) = embed (S36Drain.step c) := by
  rcases c with ⟨pc, s⟩
  rcases pc_cases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change step Program.sites ⟨.at (4351 + 0), registers s⟩ = _
    rw [step_of_resolved (s36_resolved_at ⟨0, by decide⟩) (registers s)]
    by_cases hz : s.t = 0
    all_goals simp_all [s36Expected, execute, destination, S36Drain.step, embed, write_t]
  · change step Program.sites ⟨.at (4351 + 1), registers s⟩ = _
    rw [step_of_resolved (s36_resolved_at ⟨1, by decide⟩) (registers s)]
    simp_all [s36Expected, execute, destination, S36Drain.step, embed, write_x]
  · change step Program.sites ⟨.at (4351 + 2), registers s⟩ = _
    rw [step_of_resolved (s36_resolved_at ⟨2, by decide⟩) (registers s)]
    simp_all [s36Expected, execute, destination, S36Drain.step, embed]
  · change step Program.sites ⟨.at (4351 + 3), registers s⟩ = _
    rw [step_of_resolved (s36_resolved_at ⟨3, by decide⟩) (registers s)]
    by_cases hz : s.h = 0
    all_goals simp_all [s36Expected, execute, destination, S36Drain.step, embed, write_h]
  · change step Program.sites ⟨.at (4351 + 4), registers s⟩ = _
    rw [step_of_resolved (s36_resolved_at ⟨4, by decide⟩) (registers s)]
    simp_all [s36Expected, execute, destination, S36Drain.step, embed, write_t]
  · change step Program.sites ⟨.at (4351 + 5), registers s⟩ = _
    rw [step_of_resolved (s36_resolved_at ⟨5, by decide⟩) (registers s)]
    simp_all [s36Expected, execute, destination, S36Drain.step, embed, write_x]
  · change step Program.sites ⟨.at (4351 + 6), registers s⟩ = _
    rw [step_of_resolved (s36_resolved_at ⟨6, by decide⟩) (registers s)]
    simp_all [s36Expected, execute, destination, S36Drain.step, embed]
  · change step Program.sites ⟨.at (4351 + 7), registers s⟩ = _
    rw [step_of_resolved (s36_resolved_at ⟨7, by decide⟩) (registers s)]
    by_cases hz : s.x = 0
    all_goals simp_all [s36Expected, execute, destination, S36Drain.step, embed, write_x]
  · change step Program.sites ⟨.at (4351 + 8), registers s⟩ = _
    rw [step_of_resolved (s36_resolved_at ⟨8, by decide⟩) (registers s)]
    simp_all [s36Expected, execute, destination, S36Drain.step, embed, write_h]
  · change step Program.sites ⟨.at (4351 + 9), registers s⟩ = _
    rw [step_of_resolved (s36_resolved_at ⟨9, by decide⟩) (registers s)]
    simp_all [s36Expected, execute, destination, S36Drain.step, embed]

/-- Remaining fragment duration. Unlike the full source step, the local step
stutters at its exit. This potential prevents transporting such extra stutters. -/
def fuel (c : LocalConfig) : Nat :=
  let t := c.store.t; let h := c.store.h; let x := c.store.x
  match c.pc with
  | 0 => 6*t + 7*h + 3*x + 3
  | 1 => 6*t + 7*h + 3*x + 8
  | 2 => 6*t + 7*h + 3*x + 4
  | 3 => 7*h + 3*x + 2
  | 4 => 7*h + 3*x + 8
  | 5 => 7*h + 3*x + 7
  | 6 => 7*h + 3*x + 3
  | 7 => 3*x + 1
  | 8 => 3*x + 3
  | 9 => 3*x + 2
  | _ => 0

private theorem exit_fuel (c : LocalConfig) (hp : c.pc ≤ 10) (hf : 0 < fuel c) :
    c.pc < 10 := by
  by_cases h : c.pc < 10
  · exact h
  · have he : c.pc = 10 := by omega
    simp [fuel, he] at hf

private theorem step_pc (c : LocalConfig) (hp : c.pc < 10) :
    (S36Drain.step c).pc ≤ 10 := by
  rcases c with ⟨pc, s⟩
  rcases pc_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (by_cases ht : s.t = 0) <;> (by_cases hh : s.h = 0) <;> (by_cases hx : s.x = 0) <;>
    simp [S36Drain.step, ht, hh, hx]

private theorem fuel_step (c : LocalConfig) (hp : c.pc < 10) :
    fuel c = fuel (S36Drain.step c) + 1 := by
  rcases c with ⟨pc, s⟩
  rcases pc_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (by_cases ht : s.t = 0) <;> (by_cases hh : s.h = 0) <;> (by_cases hx : s.x = 0) <;>
    simp [S36Drain.step, fuel, ht, hh, hx] <;> omega

/-- Transport only steps before the local exit, whose full-source successor
must not be confused with the local absorbing convention. -/
theorem lift_steps (h : S36Drain.Steps n a b) (hp : a.pc ≤ 10) (hn : n ≤ fuel a) :
    Steps Program.sites n (embed a) (embed b) := by
  induction h with
  | refl => exact Steps.refl _
  | @cons n a b h ih =>
    have ha : a.pc < 10 := exit_fuel a hp (by omega)
    have hf := fuel_step a ha
    have q := ih (step_pc a ha) (by omega)
    rw [← step_commutes a ha] at q
    exact Steps.cons q

/-- The exact source ordinals 4351–4360 perform the proved S36 drain, including
all unchanged registers, and reach the actual NIP entry at ordinal 4361. -/
theorem exact_pre_guard (t h : Nat) (f : Registers) :
    Steps Program.sites (6*t + 7*h + 3)
      (embed ⟨0, ⟨t, h, 0, f⟩⟩) (embed ⟨10, ⟨h, t+h, 0, f⟩⟩) := by
  apply lift_steps (S36Drain.pre_guard t h f)
  · simp
  · simp [fuel]


end K214.Source.S36Lift

namespace K214.Source
open M6.Source
def nipExpected : Array Instruction := #[
  .inc 6 (some 4362),
  .dec 5 (some 4) (some 1),
  .dec 6 (some 3) (some 2),
  .jump (some 0),
  .jump (some 5),
  .dec 6 (some 10) (some 5),
  .dec 5 (some 7) (some 6),
  .jump (some 5),
  .dec 6 (some 9) (some 8),
  .jump (some 5),
  .jump (some 11),
  .halt
]

def nipPC (j : Nat) : Nat := if j=0 then 4361 else j-1
theorem nip_resolved_at (j : Fin 12) :
    resolveAt Program.sites (nipPC j.val) = some nipExpected[j.val] := by
  have h : ∀ j : Fin 12,
      (M6.Source.PathTrie.nthSite Program.trie (nipPC j.val)).bind
        (M6.FastResolve.resolveTree Program.trie) = some nipExpected[j.val] := by
    decide +kernel
  rw [Program.resolve_tree]
  exact h j
end K214.Source

namespace K214.Source.NIPGuard
open M6.Source

abbrev Store := S36Lift.LocalStore

def configAt (n : Nat) (s : Store) : Configuration := ⟨.at n, S36Lift.registers s⟩

private theorem write_h (s : Store) (v : Nat) :
    write (S36Lift.registers s) 5 v = S36Lift.registers { s with h := v } := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h5 : r = 5 <;>
    simp_all [write, S36Lift.registers]

private theorem write_x (s : Store) (v : Nat) :
    write (S36Lift.registers s) 6 v = S36Lift.registers { s with x := v } := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;>
    simp_all [write, S36Lift.registers]

private theorem step_4361 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 4361 ⟨t, h, x, f⟩) = configAt 4362 ⟨t, h, x + 1, f⟩ := by
  change step Program.sites ⟨.at 4361, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 4361 = some nipExpected[0] :=
    nip_resolved_at ⟨0,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  simp_all [nipExpected, execute, destination, configAt, write_x]

private theorem step_extra (s : Store) :
    step Program.sites (configAt 4362 s) = configAt 0 s := by
  have h : resolveAt Program.sites 4362 = some (.jump (some 0)) := by
    rw [Program.resolve_tree]
    decide +kernel
  rw [configAt,step_of_resolved h]
  rfl

private theorem step_0 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 0 ⟨t, h, x, f⟩) = if h = 0 then configAt 4 ⟨t, h, x, f⟩ else configAt 1 ⟨t, h - 1, x, f⟩ := by
  change step Program.sites ⟨.at 0, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 0 = some nipExpected[1] :=
    nip_resolved_at ⟨1,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  by_cases hz : h = 0
  all_goals simp_all [nipExpected, execute, destination, configAt, write_h]

private theorem step_1 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 1 ⟨t, h, x, f⟩) = if x = 0 then configAt 3 ⟨t, h, x, f⟩ else configAt 2 ⟨t, h, x - 1, f⟩ := by
  change step Program.sites ⟨.at 1, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 1 = some nipExpected[2] :=
    nip_resolved_at ⟨2,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  by_cases hz : x = 0
  all_goals simp_all [nipExpected, execute, destination, configAt, write_x]

private theorem step_2 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 2 ⟨t, h, x, f⟩) = configAt 0 ⟨t, h, x, f⟩ := by
  change step Program.sites ⟨.at 2, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 2 = some nipExpected[3] :=
    nip_resolved_at ⟨3,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  simp_all [nipExpected, execute, destination, configAt]

private theorem step_3 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 3 ⟨t, h, x, f⟩) = configAt 5 ⟨t, h, x, f⟩ := by
  change step Program.sites ⟨.at 3, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 3 = some nipExpected[4] :=
    nip_resolved_at ⟨4,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  simp_all [nipExpected, execute, destination, configAt]

private theorem step_4 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 4 ⟨t, h, x, f⟩) = if x = 0 then configAt 10 ⟨t, h, x, f⟩ else configAt 5 ⟨t, h, x - 1, f⟩ := by
  change step Program.sites ⟨.at 4, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 4 = some nipExpected[5] :=
    nip_resolved_at ⟨5,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  by_cases hz : x = 0
  all_goals simp_all [nipExpected, execute, destination, configAt, write_x]

private theorem step_5 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 5 ⟨t, h, x, f⟩) = if h = 0 then configAt 7 ⟨t, h, x, f⟩ else configAt 6 ⟨t, h - 1, x, f⟩ := by
  change step Program.sites ⟨.at 5, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 5 = some nipExpected[6] :=
    nip_resolved_at ⟨6,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  by_cases hz : h = 0
  all_goals simp_all [nipExpected, execute, destination, configAt, write_h]

private theorem step_6 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 6 ⟨t, h, x, f⟩) = configAt 5 ⟨t, h, x, f⟩ := by
  change step Program.sites ⟨.at 6, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 6 = some nipExpected[7] :=
    nip_resolved_at ⟨7,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  simp_all [nipExpected, execute, destination, configAt]

private theorem step_7 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 7 ⟨t, h, x, f⟩) = if x = 0 then configAt 9 ⟨t, h, x, f⟩ else configAt 8 ⟨t, h, x - 1, f⟩ := by
  change step Program.sites ⟨.at 7, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 7 = some nipExpected[8] :=
    nip_resolved_at ⟨8,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  by_cases hz : x = 0
  all_goals simp_all [nipExpected, execute, destination, configAt, write_x]

private theorem step_8 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 8 ⟨t, h, x, f⟩) = configAt 5 ⟨t, h, x, f⟩ := by
  change step Program.sites ⟨.at 8, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 8 = some nipExpected[9] :=
    nip_resolved_at ⟨9,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  simp_all [nipExpected, execute, destination, configAt]

private theorem step_9 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 9 ⟨t, h, x, f⟩) = configAt 11 ⟨t, h, x, f⟩ := by
  change step Program.sites ⟨.at 9, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 9 = some nipExpected[10] :=
    nip_resolved_at ⟨10,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  simp_all [nipExpected, execute, destination, configAt]

private theorem step_10 (t h x : Nat) (f : Registers) :
    step Program.sites (configAt 10 ⟨t, h, x, f⟩) = ⟨.halted, S36Lift.registers ⟨t, h, x, f⟩⟩ := by
  change step Program.sites ⟨.at 10, S36Lift.registers ⟨t, h, x, f⟩⟩ = _
  have hb : resolveAt Program.sites 10 = some nipExpected[11] :=
    nip_resolved_at ⟨11,by decide⟩
  rw [step_of_resolved hb (S36Lift.registers ⟨t, h, x, f⟩)]
  simp_all [nipExpected, execute]

/-- The cleanup branch consumes H, keeping every other register unchanged. -/
theorem clear_h (h t : Nat) (f : Registers) :
    Steps Program.sites (2*h + 3) (configAt 5 ⟨t,h,0,f⟩) (configAt 11 ⟨t,0,0,f⟩) := by
  induction h with
  | zero =>
    apply Steps.cons
    rw [step_5]
    try simp
    apply Steps.cons
    rw [step_7]
    try simp
    apply Steps.cons
    rw [step_9]
    exact Steps.refl _
  | succ h ih =>
    have hn : 2*(h+1)+3 = (2*h+3)+1+1 := by omega
    rw [hn]
    apply Steps.cons
    rw [step_5]
    try simp
    apply Steps.cons
    rw [step_6]
    exact ih

theorem guard_zero (t : Nat) (f : Registers) :
    Steps Program.sites 7 (configAt 4361 ⟨t,0,0,f⟩) (configAt 11 ⟨t,0,0,f⟩) := by
  apply Steps.cons
  rw [step_4361]
  apply Steps.cons
  rw [step_extra]
  try simp
  apply Steps.cons
  rw [step_0]
  try simp
  apply Steps.cons
  rw [step_4]
  try simp
  apply Steps.cons
  rw [step_5]
  try simp
  apply Steps.cons
  rw [step_7]
  try simp
  apply Steps.cons
  rw [step_9]
  try simp
  exact Steps.refl _

theorem guard_one (t : Nat) (f : Registers) :
    Steps Program.sites 8 (configAt 4361 ⟨t,1,0,f⟩) (⟨.halted, S36Lift.registers ⟨t,0,0,f⟩⟩) := by
  apply Steps.cons
  rw [step_4361]
  apply Steps.cons
  rw [step_extra]
  try simp
  apply Steps.cons
  rw [step_0]
  try simp
  apply Steps.cons
  rw [step_1]
  try simp
  apply Steps.cons
  rw [step_2]
  try simp
  apply Steps.cons
  rw [step_0]
  try simp
  apply Steps.cons
  rw [step_4]
  try simp
  apply Steps.cons
  rw [step_10]
  try simp
  exact Steps.refl _

theorem guard_ge_two (h t : Nat) (f : Registers) :
    Steps Program.sites (2*(h+2)+7) (configAt 4361 ⟨t,h+2,0,f⟩) (configAt 11 ⟨t,0,0,f⟩) := by
  have hn : 2*(h+2)+7 = (2*h+3)+1+1+1+1+1+1+1+1 := by omega
  rw [hn]
  apply Steps.cons
  rw [step_4361]
  apply Steps.cons
  rw [step_extra]
  try simp
  apply Steps.cons
  rw [step_0]
  try simp
  apply Steps.cons
  rw [step_1]
  try simp
  apply Steps.cons
  rw [step_2]
  try simp
  apply Steps.cons
  rw [step_0]
  try simp
  apply Steps.cons
  rw [step_1]
  try simp
  apply Steps.cons
  rw [step_3]
  try simp
  exact clear_h h t f

/-- Every non-one guard value reaches stack decoding, clearing H and X. -/
theorem guard_not_one (h t : Nat) (f : Registers) (hne : h ≠ 1) :
    Steps Program.sites (2*h+7) (configAt 4361 ⟨t,h,0,f⟩) (configAt 11 ⟨t,0,0,f⟩) := by
  cases h with
  | zero => exact guard_zero t f
  | succ h => cases h with
    | zero => exact False.elim (hne rfl)
    | succ h => exact guard_ge_two h t f

private theorem steps_trans (ab : Steps sites n a b) (bc : Steps sites m b c) :
    Steps sites (n + m) a c := by
  induction ab with
  | refl => simpa using bc
  | cons h ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Steps.cons (ih bc)

/-- Exact source S36 halting branch, not an assumed macro contract. -/
theorem s36_halts_of_sum_one (t h : Nat) (f : Registers) (hs : t+h = 1) :
    Steps Program.sites (6*t + 7*h + 11)
      (configAt 4351 ⟨t,h,0,f⟩) ⟨.halted, S36Lift.registers ⟨h,0,0,f⟩⟩ := by
  have before := S36Lift.exact_pre_guard t h f
  have after := guard_one h f
  have bridge : S36Lift.embed ⟨10, ⟨h,t+h,0,f⟩⟩ = configAt 4361 ⟨h,1,0,f⟩ := by
    simp [S36Lift.embed, configAt, hs]
  rw [bridge] at before
  have q := steps_trans before after
  have hn : 6*t + 7*h + 11 = (6*t + 7*h + 3) + 8 := by omega
  rw [hn]
  exact q

/-- The nonhalting guard branch reaches stack decoding. This does not assert
that later source execution cannot halt. -/
theorem s36_reaches_stack_of_sum_ne_one (t h : Nat) (f : Registers) (hs : t+h ≠ 1) :
    Steps Program.sites (8*t + 9*h + 10)
      (configAt 4351 ⟨t,h,0,f⟩) (configAt 11 ⟨h,0,0,f⟩) := by
  have before := S36Lift.exact_pre_guard t h f
  have after := guard_not_one (t+h) h f hs
  have q := steps_trans before after
  have hn : 8*t + 9*h + 10 = (6*t + 7*h + 3) + (2*(t+h)+7) := by omega
  rw [hn]
  exact q


end K214.Source.NIPGuard

namespace K214.Source.StackDecode
open M6.Source

private def relocation : UnpairRelocation := ⟨id, fun _ => rfl, 11, 25⟩

private theorem bound : PA196.Source.Readers.Bound Program.sites relocation := by
  unfold PA196.Source.Readers.Bound
  simp only [Program.resolve_tree]
  decide +kernel

/-- The stack decoder returns directly to the physical fetch port 25. -/
theorem unpair (n : Nat) (f : Registers) :
    ∃ m, 0 < m ∧ Steps Program.sites m
      ⟨.at 11,Unpair.registers ⟨n,0,0,0,f⟩⟩
      ⟨.at 25,Unpair.registers ⟨(Cantor.decode n).2,(Cantor.decode n).1,0,0,f⟩⟩ := by
  obtain ⟨m,hm,_,hs⟩ := PA196.Source.Readers.unpair_add relocation bound n 0 f
  refine ⟨m,hm,?_⟩
  change Steps Program.sites m
    ⟨.at 11,Unpair.registers ⟨n,0,0,0,f⟩⟩
    ⟨.at 25,Unpair.registers ⟨(Cantor.decode n).2,0+(Cantor.decode n).1,0,0,f⟩⟩ at hs
  simpa only [Nat.zero_add] using hs


end K214.Source.StackDecode

namespace K214.Source.ShiftCommand
open M6.Source

def registers (t w h : Nat) (f : Registers) : Registers :=
  Unpair.registers ⟨w,h,0,0,write f 1 t⟩

def start (t w h : Nat) (f : Registers) : Configuration :=
  ⟨.at 4351,registers t w h f⟩

def normal (t w h : Nat) (f : Registers) : Configuration :=
  ⟨.at 25,registers t w h f⟩

def halted (t w h : Nat) (f : Registers) : Configuration :=
  ⟨.halted,registers t w h f⟩

private theorem register_bridge (t w h x y : Nat) (f : Registers) :
    S36Lift.registers ⟨t,h,x,Unpair.registers ⟨w,0,0,y,f⟩⟩ =
      Unpair.registers ⟨w,h,x,y,write f 1 t⟩ := by
  funext r
  by_cases h1 : r=1 <;> by_cases h2 : r=2 <;> by_cases h5 : r=5 <;>
    by_cases h6 : r=6 <;> by_cases h7 : r=7 <;>
    simp_all [S36Lift.registers,Unpair.registers,write]

theorem halt_of_sum_one (t w h : Nat) (f : Registers) (hs : t+h=1) :
    Steps Program.sites (6*t+7*h+11) (start t w h f) (halted h w 0 f) := by
  have q := NIPGuard.s36_halts_of_sum_one t h (Unpair.registers ⟨w,0,0,0,f⟩) hs
  simpa only [NIPGuard.configAt,register_bridge,start,halted,registers] using q

/-- Exact K214 Shift, including its extra root-wrap jump and stack decoder. -/
theorem normal_of_sum_ne_one (t w h : Nat) (f : Registers) (hs : t+h≠1) :
    ∃ n, 0<n ∧ Steps Program.sites n (start t w h f)
      (normal h (Cantor.decode w).2 (Cantor.decode w).1 f) := by
  have before := NIPGuard.s36_reaches_stack_of_sum_ne_one t h
    (Unpair.registers ⟨w,0,0,0,f⟩) hs
  simp only [NIPGuard.configAt,register_bridge] at before
  obtain ⟨m,hm,after⟩ := StackDecode.unpair w (write f 1 h)
  exact ⟨8*t+9*h+10+m,by omega,before.append after⟩

theorem cyclic_normal_of_sum_ne_one (t w h : Nat) (f : Registers) (hs : t+h≠1) :
    ∃ n, 0<n ∧ CycleSteps Program.sites n (start t w h f)
      (normal h (Cantor.decode w).2 (Cantor.decode w).1 f) := by
  obtain ⟨n,hn,hstep⟩ := normal_of_sum_ne_one t w h f hs
  exact ⟨n,hn,nonexit_to_cycle hstep (by simp [normal])⟩


end K214.Source.ShiftCommand

namespace K214.Source
open M6.Source

theorem command_shift_registers (n l a t w d h : Nat) :
    ShiftCommand.registers t w h (commandRegisters n l a ⟨0,0,d,0⟩) =
      commandRegisters n l a ⟨t,w,d,h⟩ := by
  funext ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Exact total Shift endpoint, including the explicit halted configuration. -/
def shiftTarget (n l : Nat) (s : PA196.Commands.Store) : Configuration :=
  if s.t + s.h = 1 then
    ⟨.halted, commandRegisters n l 0 ⟨s.h, s.w, s.d, 0⟩⟩
  else
    commandConfig 25 n l 0 ⟨s.h, (Cantor.decode s.w).2, s.d, (Cantor.decode s.w).1⟩

/-- Every Shift entry terminates in its exact halted or ordinary endpoint. -/
theorem shift_body_steps (n l : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 4351 n l 0 s) (shiftTarget n l s) := by
  rcases s with ⟨t, w, d, h⟩
  by_cases hs : t + h = 1
  · have q := ShiftCommand.halt_of_sum_one t w h
      (commandRegisters n l 0 ⟨0, 0, d, 0⟩) hs
    refine ⟨6 * t + 7 * h + 11, by omega, ?_⟩
    simpa only [ShiftCommand.start, ShiftCommand.halted, command_shift_registers,
      shiftTarget, hs, ↓reduceIte, commandConfig] using q
  · obtain ⟨m, hm, q⟩ := ShiftCommand.normal_of_sum_ne_one t w h
      (commandRegisters n l 0 ⟨0, 0, d, 0⟩) hs
    refine ⟨m, hm, ?_⟩
    simpa only [ShiftCommand.start, ShiftCommand.normal, command_shift_registers,
      shiftTarget, hs, ↓reduceIte, commandConfig] using q

/-- Exact fetch and Shift execution, with no nonhalting-branch assumption. -/
theorem shift_command_steps (n l tail : Nat) (s : PA196.Commands.Store)
    (hseed : FetchDispatch.seed n l = Cantor.pair 0 tail) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n l 0 s)
      (shiftTarget (FetchDispatch.nextN n l) tail s) := by
  obtain ⟨nf, hf, pf⟩ := fetch_command_steps n l s
  have pf' : Steps Program.sites nf (commandConfig 25 n l 0 s)
      (commandConfig 4351 (FetchDispatch.nextN n l) tail 0 s) := by
    simpa only [parsedEntry, hseed, Cantor.decode_pair, Dispatch.target,
      ↓reduceIte, Nat.zero_sub] using pf
  obtain ⟨nb, hb, pb⟩ := shift_body_steps (FetchDispatch.nextN n l) tail s
  exact ⟨nf + nb, by omega, pf'.append pb⟩

end K214.Source
