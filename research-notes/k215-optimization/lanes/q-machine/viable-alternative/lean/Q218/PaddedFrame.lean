module
public import Q218.RuntimeContracts

/-!
Extra fixed work padding for the existing source-frame convention.
This is a tape identity, not a claim that a machine run adds padding.
The old 38-cell frame and all of its theorems remain unchanged.
-/

@[expose] public section
namespace Q218.PaddedFrame
open M6.Zip M6.Runtime M6.Source

/-- Add a fixed reserve to the work padding, with a separate dynamic offset. -/
def rootFrame (padding : Nat) (path : List Bool) (extra : Nat := 0)
    (effect : Eff := .none) : SConf :=
  Q218.RuntimeContracts.rootFrame path (padding + extra) effect

/-- Literal header description; choosing padding26 gives base64. -/
theorem header (padding : Nat) (path : List Bool) (extra : Nat) (effect : Eff) :
    rootFrame padding path extra effect =
      (84, false, [.bit true],
        path.map Seg.bit ++ [.run false 1 (38 + padding + extra - path.length),
          .bit true, .box (.plain effect)]) := by
  unfold rootFrame
  rw [Q218.RuntimeContracts.root_frame_def]
  simp only [Nat.add_assoc]

/-- Fixed padding is exactly an increased gap parameter, for paths of length at most38. -/
theorem shift (padding : Nat) (path : List Bool) (hp : path.length <= 38)
    (n : Nat) (vs : List Nat) :
    conc n vs (rootFrame padding path) =
      conc (n + padding) vs (Q218.RuntimeContracts.rootFrame path) := by
  simpa only [rootFrame, Nat.add_zero, effectFile] using
    Q218.RuntimeContracts.root_frame_effect path hp padding n vs .none

/-- Instruction effects preserve the same fixed reserve and update only the dynamic gap. -/
theorem effect (padding : Nat) (path : List Bool) (hp : path.length <= 38)
    (extra n : Nat) (vs : List Nat) (e : Eff) :
    conc n vs (rootFrame padding path extra e) =
      conc (n + extra) (effectFile e vs) (rootFrame padding path) := by
  simp only [rootFrame, Nat.add_zero]
  rw [Q218.RuntimeContracts.root_frame_effect path hp (padding + extra) n vs e,
    Q218.RuntimeContracts.root_frame_effect path hp padding (n + extra) (effectFile e vs) .none]
  simp only [effectFile, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end Q218.PaddedFrame
