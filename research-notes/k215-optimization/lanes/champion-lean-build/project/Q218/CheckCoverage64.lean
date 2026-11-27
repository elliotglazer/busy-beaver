module
public import Q218.Program
public import Q218.PaddedFrame
public import M6.Source.FileInvariant
public import M6.Source.CyclicDriver

/-!
Common all-input soundness for Q218 source-instruction checks with base64 work padding.

Source indices are valid ordinals. A genuine source-root exit restarts at
ordinal zero; malformed or out-of-range targets fail their checks. Explicit
halt has its own terminal-state check. Both decrement branches are required.
This module proves no closed coverage batch and assumes no global coverage.
-/

@[expose] public section
namespace Q218.CheckCoverage64
open M6.Zip M6.Runtime M6.Source

abbrev Index := Fin 4702

/-- The old 38-cell convention plus26 fixed work cells: exact base64. -/
def rootFrame (path : List Bool) (extra : Nat := 0) (effect : Eff := .none) : SConf :=
  Q218.PaddedFrame.rootFrame 26 path extra effect

theorem root_frame_header (path : List Bool) (extra : Nat) (effect : Eff) :
    rootFrame path extra effect =
      (84, false, [.bit true],
        path.map Seg.bit ++ [.run false 1 (64 + extra - path.length),
          .bit true, .box (.plain effect)]) :=
  Q218.PaddedFrame.header 26 path extra effect

theorem root_frame_effect (path : List Bool) (hp : path.length <= 38)
    (extra n : Nat) (vs : List Nat) (effect : Eff) :
    conc n vs (rootFrame path extra effect) =
      conc (n + extra) (effectFile effect vs) (rootFrame path) :=
  Q218.PaddedFrame.effect 26 path hp extra n vs effect


def frame (i : Index) (n : Nat) (vs : List Nat) : Conf :=
  conc n vs (rootFrame (Q218.Program.path i))

/-- One genuine source step and a positive literal run, retaining all file cells. -/
def Progress (i : Index) (code : Instruction) (n : Nat) (vs : List Nat) : Prop :=
  ∃ (k : Index) (n' : Nat) (vs' : List Nat), 10 <= vs'.length ∧
    restart (execute code (readFile vs)) = ⟨.at k.val, readFile vs'⟩ ∧
    Reach1 Q218.Table.machine (frame i n vs) (frame k n' vs')

def Implements (i : Index) (code : Instruction) : Prop :=
  ∀ (n : Nat) (vs : List Nat), 10 <= vs.length →
    match code with
    | .halt => Halts Q218.Table.machine (frame i n vs)
    | _ => Progress i code n vs

/-- `none` here is genuine source exit, whose specified cyclic destination is 0. -/
def targetCheck (fuel : Nat) (i : Index) (next : Option Nat)
    (extra : Nat) (effect : Eff) (branch : Branch) : Bool :=
  if h : next.getD 0 < 4702 then
    let k : Index := ⟨next.getD 0, h⟩
    decide ((Q218.Program.path k).length <= 38) &&
      Q218.RuntimeContracts.check fuel
        ⟨branch, rootFrame (Q218.Program.path i),
          rootFrame (Q218.Program.path k) extra effect⟩
  else false

private theorem target_fields (fuel : Nat) (i : Index) (next : Option Nat)
    (extra : Nat) (effect : Eff) (branch : Branch)
    (h : targetCheck fuel i next extra effect branch = true) :
    ∃ k : Index, k.val = next.getD 0 ∧ (Q218.Program.path k).length <= 38 ∧
      Q218.RuntimeContracts.check fuel
        ⟨branch, rootFrame (Q218.Program.path i),
          rootFrame (Q218.Program.path k) extra effect⟩ = true := by
  by_cases hb : next.getD 0 < 4702
  · simp only [targetCheck, dite_eq_left hb] at h
    obtain ⟨hp, hc⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨⟨next.getD 0, hb⟩, rfl, of_decide_eq_true hp, hc⟩
  · simp only [targetCheck, dite_eq_right hb, Bool.false_eq_true] at h

/-- A finite target check supplies uniform positive literal execution. -/
theorem target_sound (fuel : Nat) (i : Index) (next : Option Nat)
    (extra : Nat) (effect : Eff) (branch : Branch)
    (h : targetCheck fuel i next extra effect branch = true) :
    ∃ k : Index, k.val = next.getD 0 ∧
      ∀ (n : Nat) (vs : List Nat), Valid branch vs →
        Reach1 Q218.Table.machine (frame i n vs)
          (frame k (n + extra) (effectFile effect vs)) := by
  obtain ⟨k, hk, hp, hc⟩ := target_fields fuel i next extra effect branch h
  refine ⟨k, hk, ?_⟩
  intro n vs hv
  have hr := Q218.RuntimeContracts.sound fuel _ hc n vs hv
  change Reach1 Q218.Table.machine
    (conc n vs (rootFrame (Q218.Program.path i)))
    (conc n vs (rootFrame (Q218.Program.path k) extra effect)) at hr
  rw [root_frame_effect _ hp extra n vs effect] at hr
  exact hr

private theorem destination_restart (next : Option Nat) (r : Registers) :
    restart ⟨destination next, r⟩ = ⟨.at (next.getD 0), r⟩ := by
  cases next <;> rfl

theorem implements_inc (fuel : Nat) (i : Index) (r : Fin 9)
    (next : Option Nat) (extra : Nat)
    (hc : targetCheck fuel i next extra (.inc (physicalRegister r)) none = true) :
    Implements i (.inc r next) := by
  obtain ⟨k, hk, hr⟩ := target_sound fuel i next extra (.inc (physicalRegister r)) none hc
  intro n vs hv
  refine ⟨k, n + extra, effectFile (.inc (physicalRegister r)) vs,
    effectFile_valid_length _ vs hv, ?_, hr n vs ⟨hv, trivial⟩⟩
  simp only [execute, destination_restart]
  rw [hk]
  congr 1
  exact (readFile_increment_with_spare vs (by omega) r).symm

theorem implements_jump (fuel : Nat) (i : Index) (next : Option Nat) (extra : Nat)
    (hc : targetCheck fuel i next extra .none none = true) :
    Implements i (.jump next) := by
  obtain ⟨k, hk, hr⟩ := target_sound fuel i next extra .none none hc
  intro n vs hv
  refine ⟨k, n + extra, vs, hv, ?_, hr n vs ⟨hv, trivial⟩⟩
  simp only [execute, destination_restart]
  rw [hk]

theorem implements_dec (fuel : Nat) (i : Index) (r : Fin 9)
    (zero positive : Option Nat) (ez ep : Nat)
    (cz : targetCheck fuel i zero ez .none (some (physicalRegister r, true)) = true)
    (cp : targetCheck fuel i positive ep (.dec (physicalRegister r))
      (some (physicalRegister r, false)) = true) :
    Implements i (.dec r zero positive) := by
  obtain ⟨kz, hkz, hrz⟩ := target_sound fuel i zero ez .none
    (some (physicalRegister r, true)) cz
  obtain ⟨kp, hkp, hrp⟩ := target_sound fuel i positive ep (.dec (physicalRegister r))
    (some (physicalRegister r, false)) cp
  intro n vs hv
  by_cases he : readFile vs r = 0
  · refine ⟨kz, n + ez, vs, hv, ?_, hrz n vs ⟨hv, he⟩⟩
    simp only [execute, he, ite_true, destination_restart]
    rw [hkz]
  · refine ⟨kp, n + ep, effectFile (.dec (physicalRegister r)) vs,
      effectFile_valid_length _ vs hv, ?_, hrp n vs ⟨hv, he⟩⟩
    simp only [execute, he, ite_false, destination_restart]
    rw [hkp]
    congr 1
    exact (readFile_decr vs (by omega) r).symm

/-- Reaching the actual terminal control is distinct from source-root exit. -/
def haltCheck (fuel : Nat) (i : Index) : Bool :=
  (exec Q218.Table.machine none (fun s => s.1 == 254) fuel
    (rootFrame (Q218.Program.path i)) false).isSome

private theorem conc_control (n : Nat) (vs : List Nat) (s : SConf) :
    (conc n vs s).q = s.1 := by
  rcases s with ⟨q, onLeft, l, r⟩
  cases onLeft <;> rfl

theorem implements_halt (fuel : Nat) (i : Index) (hc : haltCheck fuel i = true) :
    Implements i .halt := by
  intro n vs hv
  unfold haltCheck at hc
  cases he : exec Q218.Table.machine none (fun s => s.1 == 254) fuel
      (rootFrame (Q218.Program.path i)) false with
  | none => simp [he] at hc
  | some last =>
      have hr := exec_sound Q218.Table.native_boxes n (show Valid none vs from ⟨hv, trivial⟩)
        fuel (rootFrame (Q218.Program.path i)) false last he
      have hq : (conc n vs last).q = 254 := by
        rw [conc_control]
        exact beq_iff_eq.mp hr.1
      refine ⟨conc n vs last, (hr.2.2 rfl).reach, ?_⟩
      simp [M6.Zip.step, hq, Q218.Table.terminal_row]

/-- Full branch accounting for each source instruction. -/
def checkInstruction (fuel : Nat) (i : Index) : Instruction → Bool
  | .inc r next => targetCheck fuel i next 0 (.inc (physicalRegister r)) none
  | .dec r zero positive =>
      targetCheck fuel i zero 0 .none (some (physicalRegister r, true)) &&
      targetCheck fuel i positive 1 (.dec (physicalRegister r))
        (some (physicalRegister r, false))
  | .jump next => targetCheck fuel i next 0 .none none
  | .halt => haltCheck fuel i

theorem checked_instruction (fuel : Nat) (i : Index) (code : Instruction)
    (h : checkInstruction fuel i code = true) : Implements i code := by
  cases code with
  | inc r next => exact implements_inc fuel i r next 0 h
  | dec r zero positive =>
      obtain ⟨hz, hp⟩ := Bool.and_eq_true_iff.mp h
      exact implements_dec fuel i r zero positive 0 1 hz hp
  | jump next => exact implements_jump fuel i next 0 h
  | halt => exact implements_halt fuel i h

/-- Fast lookup preserves failure and is tied to the complete source array. -/
def codeAt (i : Index) : Option Instruction :=
  (M6.Source.PathTrie.nthSite Q218.Program.trie i.val).bind
    (M6.FastResolve.resolveTree Q218.Program.trie)

def checkAt (fuel : Nat) (i : Index) : Bool :=
  (codeAt i).any (checkInstruction fuel i)

theorem checked_at (fuel : Nat) (i : Index) (h : checkAt fuel i = true) :
    ∃ code, resolveAt Q218.Program.sites i.val = some code ∧ Implements i code := by
  unfold checkAt at h
  cases hc : codeAt i with
  | none => simp [hc] at h
  | some code =>
      refine ⟨code, ?_, checked_instruction fuel i code ?_⟩
      · rw [Q218.Program.resolve_tree]
        exact hc
      · simpa only [hc, Option.any_some] using h

/-- All 4702 source sites, not merely representatives of equal opcodes. -/
def Coverage : Prop :=
  ∀ i : Index, ∃ code,
    resolveAt Q218.Program.sites i.val = some code ∧ Implements i code

theorem coverage_of_checks (fuel : Nat) (h : ∀ i : Index, checkAt fuel i = true) :
    Coverage := fun i => checked_at fuel i (h i)

/-- Small independently compiled lists can be combined without one giant reduction. -/
def blockCheck (fuel : Nat) (indices : List Index) : Bool :=
  indices.all (checkAt fuel)

theorem block_sound (fuel : Nat) (indices : List Index) (h : blockCheck fuel indices = true)
    (i : Index) (hi : i ∈ indices) : checkAt fuel i = true :=
  List.all_eq_true.mp h i hi

end Q218.CheckCoverage64
