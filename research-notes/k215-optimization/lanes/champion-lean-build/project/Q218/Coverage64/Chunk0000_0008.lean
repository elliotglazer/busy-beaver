module
public import Q218.Frame64ControlPacket

/-! One exact source interval. No global coverage claim. -/
@[expose] public section
namespace Q218.Coverage64.Chunk0000_0008
open M6.Source M6.Runtime Q218.CheckCoverage64
open Q218.Frame64SampleCoverage (targetCheck_of_local)

private theorem path_eq_of_nth (i : Index) (p : Path) (op : Op)
    (h : M6.Source.PathTrie.nthSite Q218.Program.trie i.val = some ⟨p, op⟩) :
    Q218.Program.path i = p := by
  have hp := Q218.Program.path_lookup i
  rw [h] at hp
  exact (Option.some.inj hp).symm

def p0 : Path := [false, false, false, false, false, false]

private theorem path0_exact : Q218.Program.path 0 = p0 := by
  apply path_eq_of_nth 0 p0 (.dec 5)
  decide +kernel

def p1 : Path := [false, false, false, false, false, true, false, false]

private theorem path1_exact : Q218.Program.path 1 = p1 := by
  apply path_eq_of_nth 1 p1 (.dec 6)
  decide +kernel

def p2 : Path := [false, false, false, false, false, true, false, true]

private theorem path2_exact : Q218.Program.path 2 = p2 := by
  apply path_eq_of_nth 2 p2 (.continueTo 2)
  decide +kernel

def p3 : Path := [false, false, false, false, false, true, true]

private theorem path3_exact : Q218.Program.path 3 = p3 := by
  apply path_eq_of_nth 3 p3 (.breakTo 1)
  decide +kernel

def p4 : Path := [false, false, false, false, true]

private theorem path4_exact : Q218.Program.path 4 = p4 := by
  apply path_eq_of_nth 4 p4 (.dec 6)
  decide +kernel

def p5 : Path := [false, false, false, true, false, false]

private theorem path5_exact : Q218.Program.path 5 = p5 := by
  apply path_eq_of_nth 5 p5 (.dec 5)
  decide +kernel

def p6 : Path := [false, false, false, true, false, true]

private theorem path6_exact : Q218.Program.path 6 = p6 := by
  apply path_eq_of_nth 6 p6 (.continueTo 1)
  decide +kernel

def p7 : Path := [false, false, false, true, true, false, false]

private theorem path7_exact : Q218.Program.path 7 = p7 := by
  apply path_eq_of_nth 7 p7 (.dec 6)
  decide +kernel

def p8 : Path := [false, false, false, true, true, false, true]

private theorem path8_exact : Q218.Program.path 8 = p8 := by
  apply path_eq_of_nth 8 p8 (.continueTo 2)
  decide +kernel

def p9 : Path := [false, false, false, true, true, true]

private theorem path9_exact : Q218.Program.path 9 = p9 := by
  apply path_eq_of_nth 9 p9 (.breakTo 1)
  decide +kernel

def p10 : Path := [false, false, true]

private theorem path10_exact : Q218.Program.path 10 = p10 := by
  apply path_eq_of_nth 10 p10 (.halt)
  decide +kernel

theorem local_0_0 : Q218.RuntimeContracts.check 600
    ⟨some (7, true), Q218.CheckCoverage64.rootFrame p0,
      Q218.CheckCoverage64.rootFrame p4 0 .none⟩ = true := by
  decide +kernel

private theorem target_0_0 : targetCheck 600 0 (some 4) 0 .none (some (7, true)) = true := by
  apply targetCheck_of_local 600 0 (some 4) 4 0 .none (some (7, true)) rfl
  · rw [path4_exact]; decide
  · rw [path0_exact, path4_exact]
    exact local_0_0

theorem local_0_1 : Q218.RuntimeContracts.check 600
    ⟨some (7, false), Q218.CheckCoverage64.rootFrame p0,
      Q218.CheckCoverage64.rootFrame p1 1 (.dec 7)⟩ = true := by
  decide +kernel

private theorem target_0_1 : targetCheck 600 0 (some 1) 1 (.dec 7) (some (7, false)) = true := by
  apply targetCheck_of_local 600 0 (some 1) 1 1 (.dec 7) (some (7, false)) rfl
  · rw [path1_exact]; decide
  · rw [path0_exact, path1_exact]
    exact local_0_1

private theorem code_0 : codeAt 0 = some (.dec 5 (some 4) (some 1)) := by
  unfold codeAt
  decide +kernel

theorem checked_0 : checkAt 600 0 = true := by
  simp only [checkAt, code_0, Option.any_some]
  change (targetCheck 600 0 (some 4) 0 .none (some (7, true)) && targetCheck 600 0 (some 1) 1 (.dec 7) (some (7, false))) = true
  rw [target_0_0, target_0_1]
  rfl

theorem local_1_0 : Q218.RuntimeContracts.check 600
    ⟨some (8, true), Q218.CheckCoverage64.rootFrame p1,
      Q218.CheckCoverage64.rootFrame p3 0 .none⟩ = true := by
  decide +kernel

private theorem target_1_0 : targetCheck 600 1 (some 3) 0 .none (some (8, true)) = true := by
  apply targetCheck_of_local 600 1 (some 3) 3 0 .none (some (8, true)) rfl
  · rw [path3_exact]; decide
  · rw [path1_exact, path3_exact]
    exact local_1_0

theorem local_1_1 : Q218.RuntimeContracts.check 600
    ⟨some (8, false), Q218.CheckCoverage64.rootFrame p1,
      Q218.CheckCoverage64.rootFrame p2 1 (.dec 8)⟩ = true := by
  decide +kernel

private theorem target_1_1 : targetCheck 600 1 (some 2) 1 (.dec 8) (some (8, false)) = true := by
  apply targetCheck_of_local 600 1 (some 2) 2 1 (.dec 8) (some (8, false)) rfl
  · rw [path2_exact]; decide
  · rw [path1_exact, path2_exact]
    exact local_1_1

private theorem code_1 : codeAt 1 = some (.dec 6 (some 3) (some 2)) := by
  unfold codeAt
  decide +kernel

theorem checked_1 : checkAt 600 1 = true := by
  simp only [checkAt, code_1, Option.any_some]
  change (targetCheck 600 1 (some 3) 0 .none (some (8, true)) && targetCheck 600 1 (some 2) 1 (.dec 8) (some (8, false))) = true
  rw [target_1_0, target_1_1]
  rfl

theorem checked_2 : checkAt 600 2 = true := Q218.Frame64ControlPacket.checked2

theorem checked_3 : checkAt 600 3 = true := Q218.Frame64ControlPacket.checked3

theorem local_4_0 : Q218.RuntimeContracts.check 600
    ⟨some (8, true), Q218.CheckCoverage64.rootFrame p4,
      Q218.CheckCoverage64.rootFrame p10 0 .none⟩ = true := by
  decide +kernel

private theorem target_4_0 : targetCheck 600 4 (some 10) 0 .none (some (8, true)) = true := by
  apply targetCheck_of_local 600 4 (some 10) 10 0 .none (some (8, true)) rfl
  · rw [path10_exact]; decide
  · rw [path4_exact, path10_exact]
    exact local_4_0

theorem local_4_1 : Q218.RuntimeContracts.check 600
    ⟨some (8, false), Q218.CheckCoverage64.rootFrame p4,
      Q218.CheckCoverage64.rootFrame p5 1 (.dec 8)⟩ = true := by
  decide +kernel

private theorem target_4_1 : targetCheck 600 4 (some 5) 1 (.dec 8) (some (8, false)) = true := by
  apply targetCheck_of_local 600 4 (some 5) 5 1 (.dec 8) (some (8, false)) rfl
  · rw [path5_exact]; decide
  · rw [path4_exact, path5_exact]
    exact local_4_1

private theorem code_4 : codeAt 4 = some (.dec 6 (some 10) (some 5)) := by
  unfold codeAt
  decide +kernel

theorem checked_4 : checkAt 600 4 = true := by
  simp only [checkAt, code_4, Option.any_some]
  change (targetCheck 600 4 (some 10) 0 .none (some (8, true)) && targetCheck 600 4 (some 5) 1 (.dec 8) (some (8, false))) = true
  rw [target_4_0, target_4_1]
  rfl

theorem local_5_0 : Q218.RuntimeContracts.check 600
    ⟨some (7, true), Q218.CheckCoverage64.rootFrame p5,
      Q218.CheckCoverage64.rootFrame p7 0 .none⟩ = true := by
  decide +kernel

private theorem target_5_0 : targetCheck 600 5 (some 7) 0 .none (some (7, true)) = true := by
  apply targetCheck_of_local 600 5 (some 7) 7 0 .none (some (7, true)) rfl
  · rw [path7_exact]; decide
  · rw [path5_exact, path7_exact]
    exact local_5_0

theorem local_5_1 : Q218.RuntimeContracts.check 600
    ⟨some (7, false), Q218.CheckCoverage64.rootFrame p5,
      Q218.CheckCoverage64.rootFrame p6 1 (.dec 7)⟩ = true := by
  decide +kernel

private theorem target_5_1 : targetCheck 600 5 (some 6) 1 (.dec 7) (some (7, false)) = true := by
  apply targetCheck_of_local 600 5 (some 6) 6 1 (.dec 7) (some (7, false)) rfl
  · rw [path6_exact]; decide
  · rw [path5_exact, path6_exact]
    exact local_5_1

private theorem code_5 : codeAt 5 = some (.dec 5 (some 7) (some 6)) := by
  unfold codeAt
  decide +kernel

theorem checked_5 : checkAt 600 5 = true := by
  simp only [checkAt, code_5, Option.any_some]
  change (targetCheck 600 5 (some 7) 0 .none (some (7, true)) && targetCheck 600 5 (some 6) 1 (.dec 7) (some (7, false))) = true
  rw [target_5_0, target_5_1]
  rfl

theorem local_6_0 : Q218.RuntimeContracts.check 600
    ⟨none, Q218.CheckCoverage64.rootFrame p6,
      Q218.CheckCoverage64.rootFrame p5 0 .none⟩ = true := by
  decide +kernel

private theorem target_6_0 : targetCheck 600 6 (some 5) 0 .none (none) = true := by
  apply targetCheck_of_local 600 6 (some 5) 5 0 .none (none) rfl
  · rw [path5_exact]; decide
  · rw [path6_exact, path5_exact]
    exact local_6_0

private theorem code_6 : codeAt 6 = some (.jump (some 5)) := by
  unfold codeAt
  decide +kernel

theorem checked_6 : checkAt 600 6 = true := by
  simp only [checkAt, code_6, Option.any_some]
  change targetCheck 600 6 (some 5) 0 .none (none) = true
  exact target_6_0

theorem local_7_0 : Q218.RuntimeContracts.check 600
    ⟨some (8, true), Q218.CheckCoverage64.rootFrame p7,
      Q218.CheckCoverage64.rootFrame p9 0 .none⟩ = true := by
  decide +kernel

private theorem target_7_0 : targetCheck 600 7 (some 9) 0 .none (some (8, true)) = true := by
  apply targetCheck_of_local 600 7 (some 9) 9 0 .none (some (8, true)) rfl
  · rw [path9_exact]; decide
  · rw [path7_exact, path9_exact]
    exact local_7_0

theorem local_7_1 : Q218.RuntimeContracts.check 600
    ⟨some (8, false), Q218.CheckCoverage64.rootFrame p7,
      Q218.CheckCoverage64.rootFrame p8 1 (.dec 8)⟩ = true := by
  decide +kernel

private theorem target_7_1 : targetCheck 600 7 (some 8) 1 (.dec 8) (some (8, false)) = true := by
  apply targetCheck_of_local 600 7 (some 8) 8 1 (.dec 8) (some (8, false)) rfl
  · rw [path8_exact]; decide
  · rw [path7_exact, path8_exact]
    exact local_7_1

private theorem code_7 : codeAt 7 = some (.dec 6 (some 9) (some 8)) := by
  unfold codeAt
  decide +kernel

theorem checked_7 : checkAt 600 7 = true := by
  simp only [checkAt, code_7, Option.any_some]
  change (targetCheck 600 7 (some 9) 0 .none (some (8, true)) && targetCheck 600 7 (some 8) 1 (.dec 8) (some (8, false))) = true
  rw [target_7_0, target_7_1]
  rfl

theorem checked_range (i : Index)
    (lo : 0 <= i.val) (hi : i.val < 8) : checkAt 600 i = true := by
  have hs : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases hs with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have he : i = (0 : Index) := Fin.ext h0
    subst i
    exact checked_0
  · have he : i = (1 : Index) := Fin.ext h1
    subst i
    exact checked_1
  · have he : i = (2 : Index) := Fin.ext h2
    subst i
    exact checked_2
  · have he : i = (3 : Index) := Fin.ext h3
    subst i
    exact checked_3
  · have he : i = (4 : Index) := Fin.ext h4
    subst i
    exact checked_4
  · have he : i = (5 : Index) := Fin.ext h5
    subst i
    exact checked_5
  · have he : i = (6 : Index) := Fin.ext h6
    subst i
    exact checked_6
  · have he : i = (7 : Index) := Fin.ext h7
    subst i
    exact checked_7

theorem coverage_range (i : Index)
    (lo : 0 <= i.val) (hi : i.val < 8) :
    ∃ code, resolveAt Q218.Program.sites i.val = some code ∧ Implements i code :=
  checked_at 600 i (checked_range i lo hi)

end Q218.Coverage64.Chunk0000_0008
