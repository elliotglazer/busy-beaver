module
public import Q218.Table
public import M6.Source.RootFrame

/-!
Q218-specific symbolic execution contracts for the exact sparse native table.

The soundness theorem quantifies over every natural gap and every full valid
register file. Its initial progress flag is false, so a successful check
proves at least one literal transition. The frame uses the existing 38-cell
M6 source convention. This module does not assert that a source instruction
has a successful contract, or that blank startup reaches a chosen frame.
-/

@[expose] public section
namespace Q218.RuntimeContracts
open M6.Zip M6.Runtime

/-- Complete symbolic endpoints and the branch condition used by execution. -/
structure Contract where
  branch : Branch
  initial : SConf
  target : SConf
  deriving Repr

/-- A bounded symbolic check, requiring positive progress before success. -/
def check (fuel : Nat) (c : Contract) : Bool :=
  (exec Q218.Table.machine c.branch (fun s => sMatches s c.target)
    fuel c.initial false).isSome

/-- A successful check proves a positive-length run for every valid full file. -/
theorem sound (fuel : Nat) (c : Contract) (hc : check fuel c = true)
    (n : Nat) (vs : List Nat) (hv : Valid c.branch vs) :
    Reach1 Q218.Table.machine (conc n vs c.initial) (conc n vs c.target) := by
  unfold check at hc
  cases he : exec Q218.Table.machine c.branch (fun s => sMatches s c.target)
      fuel c.initial false with
  | none => simp [he] at hc
  | some last =>
      have h := exec_sound Q218.Table.native_boxes n hv fuel c.initial false last he
      have hm := sMatches_conc n vs h.1
      simpa only [hm] using h.2.2 rfl

/-- The Q218 source frame, retaining the entire register file and spare tail. -/
def rootFrame (path : List Bool) (extra : Nat := 0) (effect : Eff := .none) : SConf :=
  M6.Source.rootFrame path extra effect

/-- The exact header constant is 38 in this source-frame convention. -/
theorem root_frame_def (path : List Bool) (extra : Nat) (effect : Eff) :
    rootFrame path extra effect =
      (84, false, [.bit true],
        path.map Seg.bit ++ [.run false 1 (38 + extra - path.length),
          .bit true, .box (.plain effect)]) := rfl

/-- An offset and file effect change the concrete frame without discarding cells. -/
theorem root_frame_effect (path : List Bool) (hp : path.length ≤ 38)
    (extra n : Nat) (vs : List Nat) (effect : Eff) :
    conc n vs (rootFrame path extra effect) =
      conc (n + extra) (M6.Source.effectFile effect vs) (rootFrame path) :=
  M6.Source.rootFrame_effect path hp extra n vs effect

/-- The concrete frame contains the complete encoded register file. -/
theorem root_frame_concrete (path : List Bool) (n : Nat) (vs : List Nat) :
    conc n vs (rootFrame path) =
      zc 84 [true]
        (path ++ List.replicate (n + (38 - path.length)) false ++
          true :: sepsR vs) :=
  M6.Source.rootFrame_concrete path n vs

end Q218.RuntimeContracts