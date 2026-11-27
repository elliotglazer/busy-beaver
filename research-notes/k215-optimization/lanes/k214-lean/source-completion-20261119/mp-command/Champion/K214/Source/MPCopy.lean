module
public import M6.Source.CopyToT
public import Champion.K214.Source.Program

/-! The two exact K214 MP copies of D into T, with D preserved. -/

@[expose] public section
namespace K214.Source.MPCopy
open M6.Source

theorem first_bound : CopyToT.Bound Program.sites 4 4277 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem first_copy (d t : Nat) (f : Registers) :
    Steps Program.sites (7*d+2) (CopyToT.config 4 4277 0 d t 0 f)
      (CopyToT.config 4 4277 7 d (t+d) 0 f) :=
  CopyToT.copy (by decide) (by decide) first_bound d t f

theorem last_bound : CopyToT.Bound Program.sites 4 4343 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem last_copy (d t : Nat) (f : Registers) :
    Steps Program.sites (7*d+2) (CopyToT.config 4 4343 0 d t 0 f)
      (CopyToT.config 4 4343 7 d (t+d) 0 f) :=
  CopyToT.copy (by decide) (by decide) last_bound d t f

end K214.Source.MPCopy
