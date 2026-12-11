import CCmd

/- Exact payload order, conditional extra AX field, and forcing by the natural
   enumeration. The state stack uses lists with an implicit infinite zero tail. -/
namespace ChimeCmd

def tri (n : Nat) : Nat := n*(n+1)/2

theorem tri_step (n : Nat) : tri (n+1) = tri n + n + 1 := by
  unfold tri
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add n (n+1), Nat.mul_one]
  omega

theorem tri_mono {i j : Nat} (h : i ≤ j) : tri i ≤ tri j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri_step]; omega

theorem tri_le (i : Nat) : i ≤ tri i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [tri_step]; omega

theorem pair_bounds (a b : Nat) : a ≤ C a b ∧ b ≤ C a b := by
  change a ≤ tri (a+b)+b ∧ b ≤ tri (a+b)+b
  exact ⟨Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (tri_le _) (Nat.le_add_right ..)),Nat.le_add_left ..⟩

theorem pair_inj {a b c d : Nat} (h : C a b = C c d) : (a,b) = (c,d) := by
  change tri (a+b)+b = tri (c+d)+d at h
  by_cases lt : a+b<c+d
  · have := tri_mono lt
    rw [tri_step] at this
    omega
  by_cases gt : c+d<a+b
  · have := tri_mono gt
    rw [tri_step] at this
    omega
  rw [show a+b=c+d by omega] at h
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def U : Nat → Nat × Nat
 | 0 => (0,0)
 | n+1 =>
   match U n with
   | (0,y) => (y+1,0)
   | (x+1,y) => (x,y+1)

theorem pair_unpair (n : Nat) : C (U n).1 (U n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [U]
    cases hu : U n with
    | mk a b =>
      rw [hu] at ih
      cases a with
      | zero =>
        change tri (0+b)+b = n at ih
        change tri (b+1+0)+0 = n+1
        simpa [tri_step] using congrArg Nat.succ ih
      | succ a =>
        change tri (a+1+b)+b = n at ih
        change tri (a+(b+1))+(b+1) = n+1
        rw [show a+(b+1)=a+1+b by omega]
        omega

@[simp] theorem unpair_pair (a b : Nat) : U (C a b) = (a,b) :=
  pair_inj (pair_unpair (C a b))

theorem snd_le (n : Nat) : (U n).2 ≤ n := by
  simpa only [pair_unpair] using (pair_bounds (U n).1 (U n).2).2

open Cmd
def pack (c : Cmd) (r : Nat) : Nat :=
  match c with
  | sh => C 0 r
  | mp x => C 1 (C x r)
  | ax a x y e =>
    C (a+2) (C x (C y (match e with | none => r | some z => C z r)))

def encode : List Cmd → Nat
  | [] => 0
  | c::p => pack c (encode p) + 1

def decode (k : Nat) (m : Mem) : Cmd × Nat :=
  let tag := (U k).1
  let r := (U k).2
  if tag = 0 then (sh,r)
  else if tag = 1 then (mp (U r).1,(U r).2)
  else
    let a := tag-2
    let x := (U r).1
    let y := (U (U r).2).1
    let s := (U (U r).2).2
    if a = m.d+x then (ax a x y (some (U s).1),(U s).2)
    else (ax a x y none,s)

theorem dec_pack (c : Cmd) (m : Mem) (r : Nat) (fit : Fits c m) :
    decode (pack c r) m = (c,r) := by
  cases c with
  | sh => simp [decode,pack]
  | mp x => simp [decode,pack]
  | ax a x y e =>
    cases e <;> simp [Fits] at fit <;> simp [decode,pack,fit]

theorem dec_le (k : Nat) (m : Mem) : (decode k m).2 ≤ k := by
  have l1 := snd_le k
  have l2 := snd_le (U k).2
  have l3 := snd_le (U (U k).2).2
  have l4 := snd_le (U (U (U k).2).2).2
  simp only [decode]
  split
  · exact l1
  split
  · exact Nat.le_trans l2 l1
  split
  · exact Nat.le_trans l4 (Nat.le_trans l3 (Nat.le_trans l2 l1))
  · exact Nat.le_trans l3 (Nat.le_trans l2 l1)

end ChimeCmd
