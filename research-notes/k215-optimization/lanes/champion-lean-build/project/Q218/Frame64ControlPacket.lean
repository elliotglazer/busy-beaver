module
public import Q218.Frame64SampleCoverage

/-! Five exact source-bound control cases; not complete source coverage. -/
@[expose] public section
namespace Q218.Frame64ControlPacket
open M6.Source M6.Runtime Q218.CheckCoverage64
open Q218.Frame64SampleCoverage (targetCheck_of_local)

def padded (p : Path) : SConf := Q218.CheckCoverage64.rootFrame p

private theorem path_eq_of_nth (i : Fin 4702) (p : Path) (op : Op)
    (h : M6.Source.PathTrie.nthSite Q218.Program.trie i.val = some ⟨p, op⟩) :
    Q218.Program.path i = p := by
  have hp := Q218.Program.path_lookup i
  rw [h] at hp
  exact (Option.some.inj hp).symm

def p0 : Path := [false, false, false, false, false, false]

theorem path0 : Q218.Program.path 0 = p0 := by
  apply path_eq_of_nth 0 p0 (.dec 5)
  decide +kernel

def p2 : Path := [false, false, false, false, false, true, false, true]

theorem path2 : Q218.Program.path 2 = p2 := by
  apply path_eq_of_nth 2 p2 (.continueTo 2)
  decide +kernel

def p3 : Path := [false, false, false, false, false, true, true]

theorem path3 : Q218.Program.path 3 = p3 := by
  apply path_eq_of_nth 3 p3 (.breakTo 1)
  decide +kernel

def p5 : Path := [false, false, false, true, false, false]

theorem path5 : Q218.Program.path 5 = p5 := by
  apply path_eq_of_nth 5 p5 (.dec 5)
  decide +kernel

def p10 : Path := [false, false, true]

theorem path10 : Q218.Program.path 10 = p10 := by
  apply path_eq_of_nth 10 p10 (.halt)
  decide +kernel

def p4701 : Path := [true, true, true]

theorem path4701 : Q218.Program.path 4701 = p4701 := by
  apply path_eq_of_nth 4701 p4701 (.continueTo 3)
  decide +kernel

theorem jump2_local :
    Q218.RuntimeContracts.check 600 ⟨none, padded p2, padded p0⟩ = true := by
  decide +kernel

theorem checked2 : checkAt 600 2 = true := by
  have ht : targetCheck 600 2 (some 0) 0 .none none = true := by
    apply targetCheck_of_local 600 2 (some 0) 0 0 .none none rfl
    · rw [path0]; decide
    · rw [path2, path0]
      exact jump2_local
  have hc : codeAt 2 = some (.jump (some 0)) := by
    unfold codeAt
    decide +kernel
  simp only [checkAt, hc, Option.any_some, checkInstruction]
  exact ht

theorem jump3_local :
    Q218.RuntimeContracts.check 600 ⟨none, padded p3, padded p5⟩ = true := by
  decide +kernel

theorem checked3 : checkAt 600 3 = true := by
  have ht : targetCheck 600 3 (some 5) 0 .none none = true := by
    apply targetCheck_of_local 600 3 (some 5) 5 0 .none none rfl
    · rw [path5]; decide
    · rw [path3, path5]
      exact jump3_local
  have hc : codeAt 3 = some (.jump (some 5)) := by
    unfold codeAt
    decide +kernel
  simp only [checkAt, hc, Option.any_some, checkInstruction]
  exact ht

theorem jump543_local :
    Q218.RuntimeContracts.check 600 ⟨none, padded Q218.Frame64Sample.path543, padded Q218.Frame64Sample.path541⟩ = true := by
  decide +kernel

theorem checked543 : checkAt 600 543 = true := by
  have ht : targetCheck 600 543 (some 541) 0 .none none = true := by
    apply targetCheck_of_local 600 543 (some 541) 541 0 .none none rfl
    · rw [Q218.Frame64Sample.path541_exact]; decide
    · rw [Q218.Frame64Sample.path543_exact, Q218.Frame64Sample.path541_exact]
      exact jump543_local
  have hc : codeAt 543 = some (.jump (some 541)) := by
    unfold codeAt
    decide +kernel
  simp only [checkAt, hc, Option.any_some, checkInstruction]
  exact ht

theorem jump4701_local :
    Q218.RuntimeContracts.check 600 ⟨none, padded p4701, padded p0⟩ = true := by
  decide +kernel

theorem checked4701 : checkAt 600 4701 = true := by
  have ht : targetCheck 600 4701 (some 0) 0 .none none = true := by
    apply targetCheck_of_local 600 4701 (some 0) 0 0 .none none rfl
    · rw [path0]; decide
    · rw [path4701, path0]
      exact jump4701_local
  have hc : codeAt 4701 = some (.jump (some 0)) := by
    unfold codeAt
    decide +kernel
  simp only [checkAt, hc, Option.any_some, checkInstruction]
  exact ht

theorem halt10_local : Q218.CheckCoverage64.haltCheck 600 10 = true := by
  unfold Q218.CheckCoverage64.haltCheck
  rw [path10]
  decide +kernel

theorem checked10 : checkAt 600 10 = true := by
  have hc : codeAt 10 = some .halt := by
    unfold codeAt
    decide +kernel
  simp only [checkAt, hc, Option.any_some, checkInstruction]
  exact halt10_local

theorem covered2 : ∃ code, resolveAt Q218.Program.sites 2 = some code ∧ Implements 2 code :=
  checked_at 600 2 checked2

theorem covered3 : ∃ code, resolveAt Q218.Program.sites 3 = some code ∧ Implements 3 code :=
  checked_at 600 3 checked3

theorem covered10 : ∃ code, resolveAt Q218.Program.sites 10 = some code ∧ Implements 10 code :=
  checked_at 600 10 checked10

theorem covered543 : ∃ code, resolveAt Q218.Program.sites 543 = some code ∧ Implements 543 code :=
  checked_at 600 543 checked543

theorem covered4701 : ∃ code, resolveAt Q218.Program.sites 4701 = some code ∧ Implements 4701 code :=
  checked_at 600 4701 checked4701

end Q218.Frame64ControlPacket
