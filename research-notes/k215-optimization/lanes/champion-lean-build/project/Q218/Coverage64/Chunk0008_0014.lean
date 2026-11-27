module
public import Q218.Frame64ControlPacket

/-! One exact source interval. No global coverage claim. -/
@[expose] public section
namespace Q218.Coverage64.Chunk0008_0014
open M6.Source M6.Runtime Q218.CheckCoverage64
open Q218.Frame64SampleCoverage (targetCheck_of_local)

private theorem path_eq_of_nth (i : Index) (p : Path) (op : Op)
    (h : M6.Source.PathTrie.nthSite Q218.Program.trie i.val = some ⟨p, op⟩) :
    Q218.Program.path i = p := by
  have hp := Q218.Program.path_lookup i
  rw [h] at hp
  exact (Option.some.inj hp).symm

def p5 : Path := [false, false, false, true, false, false]

private theorem path5_exact : Q218.Program.path 5 = p5 := by
  apply path_eq_of_nth 5 p5 (.dec 5)
  decide +kernel

def p8 : Path := [false, false, false, true, true, false, true]

private theorem path8_exact : Q218.Program.path 8 = p8 := by
  apply path_eq_of_nth 8 p8 (.continueTo 2)
  decide +kernel

def p9 : Path := [false, false, false, true, true, true]

private theorem path9_exact : Q218.Program.path 9 = p9 := by
  apply path_eq_of_nth 9 p9 (.breakTo 1)
  decide +kernel

def p11 : Path := [false, true, false, false, false]

private theorem path11_exact : Q218.Program.path 11 = p11 := by
  apply path_eq_of_nth 11 p11 (.dec 2)
  decide +kernel

def p12 : Path := [false, true, false, false, true, false]

private theorem path12_exact : Q218.Program.path 12 = p12 := by
  apply path_eq_of_nth 12 p12 (.inc 7)
  decide +kernel

def p13 : Path := [false, true, false, false, true, true, false, false, false]

private theorem path13_exact : Q218.Program.path 13 = p13 := by
  apply path_eq_of_nth 13 p13 (.dec 6)
  decide +kernel

def p14 : Path := [false, true, false, false, true, true, false, false, true]

private theorem path14_exact : Q218.Program.path 14 = p14 := by
  apply path_eq_of_nth 14 p14 (.breakTo 1)
  decide +kernel

def p15 : Path := [false, true, false, false, true, true, false, true, false]

private theorem path15_exact : Q218.Program.path 15 = p15 := by
  apply path_eq_of_nth 15 p15 (.dec 7)
  decide +kernel

def p19 : Path := [false, true, false, true, false]

private theorem path19_exact : Q218.Program.path 19 = p19 := by
  apply path_eq_of_nth 19 p19 (.dec 7)
  decide +kernel

theorem local_8_0 : Q218.RuntimeContracts.check 600
    ⟨none, Q218.CheckCoverage64.rootFrame p8,
      Q218.CheckCoverage64.rootFrame p5 0 .none⟩ = true := by
  decide +kernel

private theorem target_8_0 : targetCheck 600 8 (some 5) 0 .none (none) = true := by
  apply targetCheck_of_local 600 8 (some 5) 5 0 .none (none) rfl
  · rw [path5_exact]; decide
  · rw [path8_exact, path5_exact]
    exact local_8_0

private theorem code_8 : codeAt 8 = some (.jump (some 5)) := by
  unfold codeAt
  decide +kernel

theorem checked_8 : checkAt 600 8 = true := by
  simp only [checkAt, code_8, Option.any_some]
  change targetCheck 600 8 (some 5) 0 .none (none) = true
  exact target_8_0

theorem local_9_0 : Q218.RuntimeContracts.check 600
    ⟨none, Q218.CheckCoverage64.rootFrame p9,
      Q218.CheckCoverage64.rootFrame p11 0 .none⟩ = true := by
  decide +kernel

private theorem target_9_0 : targetCheck 600 9 (some 11) 0 .none (none) = true := by
  apply targetCheck_of_local 600 9 (some 11) 11 0 .none (none) rfl
  · rw [path11_exact]; decide
  · rw [path9_exact, path11_exact]
    exact local_9_0

private theorem code_9 : codeAt 9 = some (.jump (some 11)) := by
  unfold codeAt
  decide +kernel

theorem checked_9 : checkAt 600 9 = true := by
  simp only [checkAt, code_9, Option.any_some]
  change targetCheck 600 9 (some 11) 0 .none (none) = true
  exact target_9_0

theorem checked_10 : checkAt 600 10 = true := Q218.Frame64ControlPacket.checked10

theorem local_11_0 : Q218.RuntimeContracts.check 600
    ⟨some (0, true), Q218.CheckCoverage64.rootFrame p11,
      Q218.CheckCoverage64.rootFrame p19 0 .none⟩ = true := by
  decide +kernel

private theorem target_11_0 : targetCheck 600 11 (some 19) 0 .none (some (0, true)) = true := by
  apply targetCheck_of_local 600 11 (some 19) 19 0 .none (some (0, true)) rfl
  · rw [path19_exact]; decide
  · rw [path11_exact, path19_exact]
    exact local_11_0

theorem local_11_1 : Q218.RuntimeContracts.check 600
    ⟨some (0, false), Q218.CheckCoverage64.rootFrame p11,
      Q218.CheckCoverage64.rootFrame p12 1 (.dec 0)⟩ = true := by
  decide +kernel

private theorem target_11_1 : targetCheck 600 11 (some 12) 1 (.dec 0) (some (0, false)) = true := by
  apply targetCheck_of_local 600 11 (some 12) 12 1 (.dec 0) (some (0, false)) rfl
  · rw [path12_exact]; decide
  · rw [path11_exact, path12_exact]
    exact local_11_1

private theorem code_11 : codeAt 11 = some (.dec 2 (some 19) (some 12)) := by
  unfold codeAt
  decide +kernel

theorem checked_11 : checkAt 600 11 = true := by
  simp only [checkAt, code_11, Option.any_some]
  change (targetCheck 600 11 (some 19) 0 .none (some (0, true)) && targetCheck 600 11 (some 12) 1 (.dec 0) (some (0, false))) = true
  rw [target_11_0, target_11_1]
  rfl

theorem local_12_0 : Q218.RuntimeContracts.check 600
    ⟨none, Q218.CheckCoverage64.rootFrame p12,
      Q218.CheckCoverage64.rootFrame p13 0 (.inc 5)⟩ = true := by
  decide +kernel

private theorem target_12_0 : targetCheck 600 12 (some 13) 0 (.inc 5) (none) = true := by
  apply targetCheck_of_local 600 12 (some 13) 13 0 (.inc 5) (none) rfl
  · rw [path13_exact]; decide
  · rw [path12_exact, path13_exact]
    exact local_12_0

private theorem code_12 : codeAt 12 = some (.inc 7 (some 13)) := by
  unfold codeAt
  decide +kernel

theorem checked_12 : checkAt 600 12 = true := by
  simp only [checkAt, code_12, Option.any_some]
  change targetCheck 600 12 (some 13) 0 (.inc 5) (none) = true
  exact target_12_0

theorem local_13_0 : Q218.RuntimeContracts.check 600
    ⟨some (8, true), Q218.CheckCoverage64.rootFrame p13,
      Q218.CheckCoverage64.rootFrame p15 0 .none⟩ = true := by
  decide +kernel

private theorem target_13_0 : targetCheck 600 13 (some 15) 0 .none (some (8, true)) = true := by
  apply targetCheck_of_local 600 13 (some 15) 15 0 .none (some (8, true)) rfl
  · rw [path15_exact]; decide
  · rw [path13_exact, path15_exact]
    exact local_13_0

theorem local_13_1 : Q218.RuntimeContracts.check 600
    ⟨some (8, false), Q218.CheckCoverage64.rootFrame p13,
      Q218.CheckCoverage64.rootFrame p14 1 (.dec 8)⟩ = true := by
  decide +kernel

private theorem target_13_1 : targetCheck 600 13 (some 14) 1 (.dec 8) (some (8, false)) = true := by
  apply targetCheck_of_local 600 13 (some 14) 14 1 (.dec 8) (some (8, false)) rfl
  · rw [path14_exact]; decide
  · rw [path13_exact, path14_exact]
    exact local_13_1

private theorem code_13 : codeAt 13 = some (.dec 6 (some 15) (some 14)) := by
  unfold codeAt
  decide +kernel

theorem checked_13 : checkAt 600 13 = true := by
  simp only [checkAt, code_13, Option.any_some]
  change (targetCheck 600 13 (some 15) 0 .none (some (8, true)) && targetCheck 600 13 (some 14) 1 (.dec 8) (some (8, false))) = true
  rw [target_13_0, target_13_1]
  rfl

theorem checked_range (i : Index)
    (lo : 8 <= i.val) (hi : i.val < 14) : checkAt 600 i = true := by
  have hs : i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 := by omega
  rcases hs with h0 | h1 | h2 | h3 | h4 | h5
  · have he : i = (8 : Index) := Fin.ext h0
    subst i
    exact checked_8
  · have he : i = (9 : Index) := Fin.ext h1
    subst i
    exact checked_9
  · have he : i = (10 : Index) := Fin.ext h2
    subst i
    exact checked_10
  · have he : i = (11 : Index) := Fin.ext h3
    subst i
    exact checked_11
  · have he : i = (12 : Index) := Fin.ext h4
    subst i
    exact checked_12
  · have he : i = (13 : Index) := Fin.ext h5
    subst i
    exact checked_13

theorem coverage_range (i : Index)
    (lo : 8 <= i.val) (hi : i.val < 14) :
    ∃ code, resolveAt Q218.Program.sites i.val = some code ∧ Implements i code :=
  checked_at 600 i (checked_range i lo hi)

end Q218.Coverage64.Chunk0008_0014
