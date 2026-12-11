import SCmd
namespace ChimeCmd.Spruce
open Cmd
def pack (c : Cmd) (r : Nat) : Nat :=
  match c with
  | sh => C 0 r
  | mp x => C 1 (C x r)
  | ax a x y e =>
    C (a+2) (C x (C y (match e with | none => r | some z => C z r - if a=y then C 0 a else 0)))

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
    let w := s + if a=m.h+y then C 0 a else 0
    if a = m.d+x ∨ a=m.h+y then (ax a x y (some (U w).1),(U w).2)
    else (ax a x y none,s)

theorem dec_pack (c : Cmd) (m : Mem) (r : Nat) (fit : Fits c m) :
    decode (pack c r) m = (c,r) := by
  cases c with
  | sh => simp [decode,pack]
  | mp x => simp [decode,pack]
  | ax a x y e =>
    cases e with
    | none =>
      simp only [Fits] at fit
      simp [pack,decode,fit]
    | some z =>
      simp only [Fits] at fit
      obtain ⟨h1,h2,rfl⟩ := fit
      have ht : (if a=y then C 0 a else 0) ≤ C (a+1) r := by
        split
        · have hl := tri_mono (Nat.le_add_right (a+1) r)
          rw [tri_step a] at hl
          change tri (0+a)+a ≤ tri (a+1+r)+r
          rw [Nat.zero_add]
          omega
        · exact Nat.zero_le _
      simp only [pack,decode,unpair_pair,Nat.add_sub_cancel]
      simp [h2, Nat.sub_add_cancel ht]; exact fun ha => h2.mp (h1.resolve_left ha)

theorem walk_le (v u : Nat) : (U (v+u)).2 ≤ (U v).2 + u := by
  induction u with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [←Nat.add_assoc, U]
    cases he : U (v+i) with
    | mk a b =>
      rw [he] at ih
      cases a <;> simp only at * <;> omega

theorem carry_le (v a : Nat) : (U (v+C 0 a)).2 ≤ v+a := by
  have h := walk_le (C 0 a) v
  rw [unpair_pair, Nat.add_comm (C 0 a) v, Nat.add_comm a v] at h
  exact h

theorem growth (k : Nat) (m : Mem) :
    C 0 (decode k m).2 ≤ k := by
  have h2 := snd_le (U k).2
  have h3 := snd_le (U (U k).2).2
  have h4 := snd_le (U (U (U k).2).2).2
  have h5 := carry_le (U (U (U k).2).2).2 ((U k).1-2)
  have hc := pair_unpair k
  have lo : (decode k m).2 ≤ (U k).2 ∨ (decode k m).2 < (U k).1+(U k).2 := by
    simp only [decode]
    split
    · exact .inl (Nat.le_refl _)
    split
    · exact .inl h2
    split
    · split <;> simp only [Nat.add_zero] at * <;> omega
    · exact .inl (by omega)
  change tri ((U k).1+(U k).2)+(U k).2=k at hc
  change tri (0+(decode k m).2)+(decode k m).2 ≤ k
  rw [Nat.zero_add]
  rcases lo with h|h
  · have e := tri_mono (Nat.le_trans h (Nat.le_add_left (U k).2 (U k).1))
    omega
  · have e := tri_mono h
    rw [tri_step] at e
    omega

theorem dec_le (k : Nat) (m : Mem) : (decode k m).2 ≤ k :=
  Nat.le_trans (pair_bounds 0 _).2 (growth k m)

end ChimeCmd.Spruce
