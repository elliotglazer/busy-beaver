module
public import Q218.CheckCoverage64

/-! Four bounded checks at the base64 frame, including all three branches
that exhausted symbolic padding at base38. No global coverage claim. -/
@[expose] public section
namespace Q218.Frame64Sample
open M6.Source M6.Runtime

private theorem path_eq_of_nth (i : Fin 4702) (p : Path) (op : Op)
    (h : M6.Source.PathTrie.nthSite Q218.Program.trie i.val = some ⟨p, op⟩) :
    Q218.Program.path i = p := by
  have hp := Q218.Program.path_lookup i
  rw [h] at hp
  exact (Option.some.inj hp).symm

def path28 : Path := [true, false, false, false, true, false, true, false]

theorem path28_exact : Q218.Program.path 28 = path28 := by
  apply path_eq_of_nth 28 path28 (.inc 8)
  decide +kernel

def path29 : Path := [true, false, false, false, true, false, true, true, false]

theorem path29_exact : Q218.Program.path 29 = path29 := by
  apply path_eq_of_nth 29 path29 (.inc 6)
  decide +kernel

def path541 : Path := [true, false, true, false, true, false, false, true, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, true, true, false, false, true, true, false, true, true, false, true, false]

theorem path541_exact : Q218.Program.path 541 = path541 := by
  apply path_eq_of_nth 541 path541 (.dec 6)
  decide +kernel

def path542 : Path := [true, false, true, false, true, false, false, true, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, true, true, false, false, true, true, false, true, true, false, true, true, false]

theorem path542_exact : Q218.Program.path 542 = path542 := by
  apply path_eq_of_nth 542 path542 (.inc 1)
  decide +kernel

def path543 : Path := [true, false, true, false, true, false, false, true, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, true, true, false, false, true, true, false, true, true, false, true, true, true]

theorem path543_exact : Q218.Program.path 543 = path543 := by
  apply path_eq_of_nth 543 path543 (.continueTo 2)
  decide +kernel

def path544 : Path := [true, false, true, false, true, false, false, true, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, true, true, false, false, true, true, false, true, true, true]

theorem path544_exact : Q218.Program.path 544 = path544 := by
  apply path_eq_of_nth 544 path544 (.continueTo 3)
  decide +kernel

theorem inc28_checked :
    Q218.RuntimeContracts.check 600
      ⟨none, Q218.CheckCoverage64.rootFrame path28, Q218.CheckCoverage64.rootFrame path29 0 (.inc 1)⟩ = true := by
  decide +kernel

theorem dec541_zero_checked :
    Q218.RuntimeContracts.check 600
      ⟨some (8, true), Q218.CheckCoverage64.rootFrame path541, Q218.CheckCoverage64.rootFrame path544 0 (.none)⟩ = true := by
  decide +kernel

theorem dec541_positive_checked :
    Q218.RuntimeContracts.check 600
      ⟨some (8, false), Q218.CheckCoverage64.rootFrame path541, Q218.CheckCoverage64.rootFrame path542 1 (.dec 8)⟩ = true := by
  decide +kernel

theorem inc542_checked :
    Q218.RuntimeContracts.check 600
      ⟨none, Q218.CheckCoverage64.rootFrame path542, Q218.CheckCoverage64.rootFrame path543 0 (.inc 2)⟩ = true := by
  decide +kernel

end Q218.Frame64Sample
