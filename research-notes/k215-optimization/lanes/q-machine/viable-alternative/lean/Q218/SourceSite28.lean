module
public import Q218.RuntimeContracts

/-!
One exact Q218 source-site contract. In the pinned source.sites.json,
ordinal 28 is CI8 at 10001010 and ordinal 29 is the next site at 100010110.
The source-to-physical register mapping sends register 8 to cell 1.

The symbolic check below has no concrete register values or gap bound.
The full source-array/ordinal binding is still a separate integration step;
this module fixes these two literal paths and the exact instruction effect.
-/

@[expose] public section
namespace Q218.SourceSite28
open M6.Zip M6.Runtime M6.Source

/-- Exact path of source ordinal 28, whose instruction is CI8. -/
def sourcePath : List Bool := [true, false, false, false, true, false, true, false]

/-- Exact path of the following source ordinal, 29. -/
def targetPath : List Bool := [true, false, false, false, true, false, true, true, false]

/-- Increment cell 1, keeping the complete file and appending the runtime spare. -/
def contract : Q218.RuntimeContracts.Contract :=
  ⟨none, Q218.RuntimeContracts.rootFrame sourcePath,
    Q218.RuntimeContracts.rootFrame targetPath 0 (.inc 1)⟩

/-- Finite symbolic validation against the exact Q218 table. -/
theorem checked : Q218.RuntimeContracts.check 240 contract = true := by
  decide +kernel

/-- The source instruction is realized for every gap and valid complete file. -/
theorem literal_reach (n : Nat) (vs : List Nat) (hv : 10 <= vs.length) :
    Reach1 Q218.Table.machine
      (conc n vs (Q218.RuntimeContracts.rootFrame sourcePath))
      (conc n (incr 1 vs ++ [1]) (Q218.RuntimeContracts.rootFrame targetPath)) := by
  have h := Q218.RuntimeContracts.sound 240 contract checked n vs ⟨hv, trivial⟩
  change Reach1 Q218.Table.machine
    (conc n vs (Q218.RuntimeContracts.rootFrame sourcePath))
    (conc n vs (Q218.RuntimeContracts.rootFrame targetPath 0 (.inc 1))) at h
  rw [Q218.RuntimeContracts.root_frame_effect targetPath (by decide) 0 n vs (.inc 1)] at h
  simpa only [Nat.add_zero, effectFile] using h

/-- The exact physical effect increments source register 8 and preserves the others. -/
theorem register_effect (vs : List Nat) (hv : 10 <= vs.length) :
    readFile (incr 1 vs ++ [1]) =
      write (readFile vs) (8 : Fin 9) (readFile vs (8 : Fin 9) + 1) :=
  readFile_increment_with_spare vs (Nat.le_trans (by decide : 9 <= 10) hv) (8 : Fin 9)

/-- This file effect is the semantics of CI8 with successor ordinal 29. -/
theorem source_effect (vs : List Nat) (hv : 10 <= vs.length) :
    execute (.inc (8 : Fin 9) (some 29)) (readFile vs) =
      ⟨.at 29, readFile (incr 1 vs ++ [1])⟩ := by
  exact congrArg (fun r => (⟨.at 29, r⟩ : Configuration)) (register_effect vs hv).symm

end Q218.SourceSite28
