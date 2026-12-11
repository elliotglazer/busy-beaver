/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CSerial

/- Raw swapped formulas and fixed implicational templates specialized from
   arith167/JCProofArith.lean. See rawgen.py. -/
namespace ChimeCmd
abbrev cISwA := I
abbrev cQSwA := Q
def M (x y : Nat) := I x y + 2
def E (x y : Nat) := I x y + 3
def D (_h : Nat) : Nat := 2
def N (h x : Nat) := I x (D h)
def A16 (a d h : Nat) := I (Q d (I (I (Q d h) a) a)) (I (N d (Q d a)) h)
def cAxA7SwA (a d h u : Nat) := I (I (I a u) d) (I (I d a) (I h a))
def J (a d h : Nat) := I (M a d) (M a h)
def A34 (a d h : Nat) := I (I (J a d h) (I (I (M d a) (M h a)) (E h d))) (E h d)
def VM (a d h : Nat) := I (I a (M d h)) (Q a (I a (M d h)))
def B (a d : Nat) := Q d (I (Q d (I (I (M d a) a) a)) a)
def Y (a d h : Nat) := Q h (I (Q h (I (Q a (J a d h)) (B a d))) a)
def P (a d h : Nat) := Q d (I (Y a d h) (M d a))
def R (d h : Nat) := Q d (E h d)
def K (a d h : Nat) := I (A34 a d h) (I (VM a d h) (Q a (Q d (I (P a d h) (I (B a d) (E h d))))))
def G (a d h : Nat) := N d (K a d h)
def raw : Schemes := ⟨A16,cAxA7SwA,G⟩

theorem pa_left_le_cISw (x y : Nat) : x ≤ cISwA x y := by
  have := pair_bounds y x
  unfold cISwA I
  omega

theorem pa_right_le_cISw (x y : Nat) : y ≤ cISwA x y := by
  have := pair_bounds y x
  unfold cISwA I
  omega

structure Hilbert where
  R : Nat → Prop
  i : Nat → Nat → Nat
  left : ∀ a b, a ≤ i a b
  right : ∀ a b, b ≤ i a b
  z : R 0
  mp : ∀ {a b}, R (i a b) → R a → R b
  a7 : ∀ a d h u, u ≤ d → R (i (i (i a u) d) (i (i d a) (i h a)))

namespace Hilbert
variable (G : Hilbert)
private theorem swA_luk1 (v0 v1 v2 v3 : Nat) (h0 : Nat.le v1 v2) :
    G.R (G.i (G.i (G.i v0 v1) v2) (G.i (G.i v2 v0) (G.i v3 v0))) :=
  G.a7 v0 v2 v3 v1 h0

private theorem swA_luk2 (v0 v1 v2 v3 v4 : Nat) (h0 : Nat.le v3 v0) :
    G.R (G.i (G.i (G.i (G.i v0 v1) (G.i v2 v1)) (G.i v1 v3))
      (G.i v4 (G.i v1 v3))) :=
  G.mp (swA_luk1 G (G.i v1 v3) v0 (G.i (G.i v0 v1) (G.i v2 v1)) v4
    (Nat.le_trans (G.left v0 v1) (G.left _ _)))
      (swA_luk1 G v1 v3 v0 v2 h0)

private theorem swA_luk3 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : Nat.le v2 v3) :
    G.R (G.i (G.i (G.i v0 (G.i v1 v2)) (G.i (G.i v3 v1)
      (G.i v4 v1))) (G.i v5 (G.i (G.i v3 v1) (G.i v4 v1)))) :=
  G.mp (swA_luk1 G (G.i (G.i v3 v1) (G.i v4 v1)) (G.i v1 v2)
    (G.i v0 (G.i v1 v2)) v5
    (G.right v0 (G.i v1 v2))) (swA_luk2 G v3 v1 v4 v2 v0 h0)

private theorem swA_luk4 (v0 v1 v2 v3 : Nat) :
    G.R (G.i v0 (G.i (G.i (G.i v1 v2) v1) (G.i v3 v1))) :=
  G.mp (swA_luk3 G (G.i v1 (0)) v1 v2 (G.i v1 v2) v3 v0
    (G.right v1 v2))
    (swA_luk1 G v1 (0) (G.i v1 v2) v3 (Nat.zero_le _))

private theorem swA_luk5 (v0 v1 v2 : Nat) :
    G.R (G.i (G.i (G.i v0 v1) v0) (G.i v2 v0)) :=
  G.mp (swA_luk4 G (0) v0 v1 v2) (G.z)

private theorem swA_luk6 (v0 v1 v2 v3 : Nat) :
    G.R (G.i (G.i (G.i v0 v1) (G.i v1 v2)) (G.i v3 (G.i v1 v2))) :=
  G.mp (swA_luk1 G (G.i v1 v2) v1 (G.i v0 v1) v3 (G.right v0 v1))
    (swA_luk5 G v1 v2 v0)

private theorem swA_luk7 (v0 v1 v2 v3 v4 : Nat) :
    G.R (G.i (G.i (G.i v0 (G.i v1 v2)) (G.i v3 v1)) (G.i v4
      (G.i v3 v1))) :=
  G.mp (swA_luk1 G (G.i v3 v1) (G.i v1 v2) (G.i v0 (G.i v1 v2)) v4
    (G.right v0 (G.i v1 v2))) (swA_luk6 G v3 v1 v2 v0)

private theorem swA_luk8 (v0 v1 v2 v3 v4 v5 : Nat) :
    G.R (G.i (G.i (G.i v0 (G.i v1 v2)) (G.i v3 (G.i v2 v4)))
      (G.i v5 (G.i v3 (G.i v2 v4)))) :=
  G.mp (swA_luk1 G (G.i v3 (G.i v2 v4)) (G.i v1 v2) (G.i v0
    (G.i v1 v2)) v5
    (G.right v0 (G.i v1 v2))) (swA_luk7 G v3 v2 v4 v1 v0)

private theorem swA_luk9 (v0 v1 v2 v3 : Nat) :
    G.R (G.i v0 (G.i (G.i (G.i v1 v2) v3) (G.i v2 v3))) :=
  G.mp (swA_luk8 G (G.i v3 (0)) v1 v2 (G.i (G.i v1 v2) v3) v3 v0)
    (swA_luk1 G v3 (0) (G.i v1 v2) v2 (Nat.zero_le _))

private theorem swA_luk10 (v0 v1 v2 : Nat) :
    G.R (G.i (G.i (G.i v0 v1) v2) (G.i v1 v2)) :=
  G.mp (swA_luk9 G (0) v0 v1 v2) (G.z)

private theorem swA_luk11 (v0 v1 v2 : Nat) :
    G.R (G.i v0 (G.i (G.i v0 v1) (G.i v2 v1))) :=
  G.mp (swA_luk10 G (G.i v1 (0)) v0 (G.i (G.i v0 v1)
    (G.i v2 v1)))
    (swA_luk1 G v1 (0) v0 v2 (Nat.zero_le _))

private theorem swA_luk12 (v0 v1 v2 v3 v4 : Nat) :
    G.R (G.i (G.i (G.i (G.i (G.i v0 v1) v2) (G.i v3 v2)) v0)
      (G.i v4 v0)) :=
  G.mp (swA_luk1 G v0 v1 (G.i (G.i (G.i v0 v1) v2) (G.i v3 v2)) v4
    (Nat.le_trans (Nat.le_trans (G.right v0 v1) (G.left _ _))
      (G.left _ _)))
    (swA_luk11 G (G.i v0 v1) v2 v3)

private theorem swA_luk13 (v0 v1 v2 v3 v4 v5 : Nat) :
    G.R (G.i (G.i (G.i v0 v1) (G.i (G.i (G.i v1 v2) v3)
      (G.i v4 v3))) (G.i v5 (G.i (G.i (G.i v1 v2) v3) (G.i v4 v3)))) :=
  G.mp (swA_luk1 G (G.i (G.i (G.i v1 v2) v3) (G.i v4 v3)) v1
    (G.i v0 v1) v5
    (G.right v0 v1)) (swA_luk12 G v1 v2 v3 v4 v0)

private theorem swA_luk14 (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    G.R (G.i (G.i (G.i v0 (G.i (G.i (G.i v1 v2) v3)
      (G.i v4 v3))) (G.i v5 v1)) (G.i v6 (G.i v5 v1))) :=
  G.mp (swA_luk1 G (G.i v5 v1) (G.i (G.i (G.i v1 v2) v3)
    (G.i v4 v3))
    (G.i v0 (G.i (G.i (G.i v1 v2) v3) (G.i v4 v3))) v6
    (G.right v0 _)) (swA_luk13 G v5 v1 v2 v3 v4 v0)

private theorem swA_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    G.R (G.i (G.i (G.i v0 (G.i v1 v2)) (G.i v3
      (G.i (G.i (G.i v2 v4) v5) (G.i v6 v5))))
      (G.i v7 (G.i v3 (G.i (G.i (G.i v2 v4) v5) (G.i v6 v5))))) :=
  G.mp (swA_luk1 G (G.i v3 (G.i (G.i (G.i v2 v4) v5) (G.i v6 v5)))
    (G.i v1 v2)
    (G.i v0 (G.i v1 v2)) v7 (G.right v0 (G.i v1 v2)))
      (swA_luk14 G v3 v2 v4 v5 v6 v1 v0)

private theorem swA_luk16 (v0 v1 v2 v3 v4 v5 : Nat) :
    G.R (G.i v0 (G.i (G.i (G.i v1 v2) (G.i v3 v4)) (G.i
      (G.i (G.i v2 v5) v4) (G.i v3 v4)))) :=
  G.mp (swA_luk15 G (G.i (G.i v3 v4) (0)) v1 v2 (G.i (G.i v1 v2)
    (G.i v3 v4)) v5 v4 v3 v0)
    (swA_luk1 G (G.i v3 v4) (0) (G.i v1 v2) (G.i (G.i v2 v5) v4)
      (Nat.zero_le _))

private theorem swA_luk17 (v0 v1 v2 v3 v4 : Nat) :
    G.R (G.i (G.i (G.i v0 v1) (G.i v2 v3)) (G.i
      (G.i (G.i v1 v4) v3) (G.i v2 v3))) :=
  G.mp (swA_luk16 G (0) v0 v1 v2 v3 v4) (G.z)

private theorem swA_luk18 (v0 v1 v2 v3 : Nat) :
    G.R (G.i (G.i (G.i v0 v1) (G.i v2 v3)) (G.i (G.i v0 v3)
      (G.i v2 v3))) :=
  G.mp (swA_luk17 G (G.i v3 (0)) v0 (G.i v0 v3) (G.i v2 v3) v1)
    (swA_luk1 G v3 (0) v0 v2 (Nat.zero_le _))

private theorem swA_luk19 (v0 v1 v2 v3 : Nat) :
    G.R (G.i (G.i v0 (G.i v1 v2)) (G.i (G.i (G.i v0 v3) v2)
      (G.i v1 v2))) :=
  G.mp (swA_luk18 G v0 v3 (G.i (G.i v0 v3) v2) (G.i v1 v2)) (swA_luk11 G
    (G.i v0 v3) v2 v1)

private theorem swA_luk20 (v0 v1 v2 v3 v4 : Nat) (h0 : Nat.le v1 v2) :
    G.R (G.i (G.i (G.i (G.i (G.i v0 v1) v2) v3) (G.i v4 v0))
      (G.i (G.i v2 v0) (G.i v4 v0))) :=
  G.mp (swA_luk19 G (G.i (G.i v0 v1) v2) (G.i v2 v0) (G.i v4 v0) v3)
    (swA_luk1 G v0 v1 v2 v4 h0)

private theorem swA_luk21 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : Nat.le v3 v0) :
    G.R (G.i (G.i (G.i (G.i v0 v1) (G.i v2 v1))
      (G.i (G.i (G.i v1 v3) v0) v4))
      (G.i v5 (G.i (G.i (G.i v1 v3) v0) v4))) :=
  G.mp (swA_luk1 G (G.i (G.i (G.i v1 v3) v0) v4) (G.i v2 v1)
    (G.i (G.i v0 v1) (G.i v2 v1)) v5
    (G.right (G.i v0 v1) (G.i v2 v1))) (swA_luk20 G v1 v3 v0 v4 v2 h0)

private theorem swA_luk22 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : Nat.le v3 (G.i v4 v2))
    (h1 : Nat.le v5 v4) :
    G.R (G.i v0 (G.i (G.i (G.i (G.i v1 v2) v3) (G.i v4 v2)) (G.i
      (G.i (G.i v2 v5) v4) (G.i v1 v2)))) :=
  G.mp (swA_luk21 G (G.i v4 v2) (G.i v1 v2) (G.i (G.i v2 v5) v4) v3
    (G.i (G.i (G.i v2 v5) v4) (G.i v1 v2)) v0 h0)
    (swA_luk21 G v4 v2 v1 v5 (G.i v1 v2) (G.i (G.i (G.i v1 v2) v3)
      (G.i v4 v2)) h1)

private theorem swA_luk23 (v0 v1 v2 v3 v4 : Nat) (h0 : Nat.le v2 (G.i v3 v1)) (h1 : Nat.le v4 v3) :
    G.R (G.i (G.i (G.i (G.i v0 v1) v2) (G.i v3 v1)) (G.i
      (G.i (G.i v1 v4) v3) (G.i v0 v1))) :=
  G.mp (swA_luk22 G (0) v0 v1 v2 v3 v4 h0 h1) (G.z)

private theorem swA_luk24 (v0 v1 v2 v3 v4 : Nat) (h0 : Nat.le v4 v0) :
    G.R (G.i (G.i (G.i (G.i v0 v1) v2) (G.i v3 v1)) (G.i
      (G.i (G.i v1 v4) v0) (G.i v3 v1))) :=
  G.mp (swA_luk17 G (G.i (G.i v3 v1) (0)) (G.i v0 v1) (G.i
    (G.i v1 v4) v0) (G.i v3 v1) v2)
    (swA_luk23 G v3 v1 (0) v0 v4 (Nat.zero_le _) h0)

private theorem swA_luk25 (v0 v1 v2 v3 : Nat) (h0 : Nat.le v2 v3) :
    G.R (G.i (G.i (G.i (G.i v0 v1) v2) v3) (G.i (G.i v3 v1)
      (G.i v0 v1))) :=
  G.mp (swA_luk24 G v3 (G.i v0 v1) (G.i v0 v1) (G.i v3 v1) v2 h0)
    (swA_luk18 G v3 (G.i v0 v1) v0 v1)

private theorem swA_luk26 (v0 v1 : Nat) : G.R (G.i v0 (G.i v1 v1)) :=
  G.mp (swA_luk6 G (G.i v1 (0)) v1 v1 v0) (swA_luk5 G v1 (0) v1)

private theorem swA_cId (a : Nat) : G.R (G.i a a) :=
  G.mp (swA_luk26 G (0) a) (G.z)

private theorem swA_luk28 (v0 v1 v2 : Nat) (h0 : Nat.le v1 v2) :
    G.R (G.i (G.i (G.i v0 v1) v2) (G.i (G.i v2 v0) v0)) :=
  G.mp (swA_luk24 G v2 v0 v0 (G.i v2 v0) v1 h0) (swA_cId G (G.i
    (G.i v2 v0) v0))

theorem swA_luk29 (v0 v1 : Nat) : G.R (G.i v0 (G.i (G.i v0 v1) v1)) :=
  G.mp (swA_luk10 G (G.i v1 (0)) v0 (G.i (G.i v0 v1) v1))
    (swA_luk28 G v1 (0) v0 (Nat.zero_le _))

private theorem swA_luk30 (v0 v1 v2 : Nat) :
    G.R (G.i (G.i v0 v1) (G.i (G.i (G.i v0 v2) v1) v1)) :=
  G.mp (swA_luk18 G v0 v2 (G.i (G.i v0 v2) v1) v1) (swA_luk29 G
    (G.i v0 v2) v1)

private theorem swA_luk31 (v0 v1 v2 v3 : Nat) :
    G.R (G.i (G.i (G.i (G.i v0 v1) v2)
      (G.i (G.i (G.i v0 v3) v1) v1)) (G.i (G.i (G.i v0 v3) v1) v1)) :=
  G.mp (swA_luk30 G (G.i v0 v1) (G.i (G.i (G.i v0 v3) v1) v1) v2)
    (swA_luk30 G v0 v1 v3)

private theorem swA_luk32 (v0 v1 v2 v3 : Nat) :
    G.R (G.i (G.i (G.i (G.i (G.i v0 v1) v2) v2) v3) (G.i
      (G.i v0 v2) v3)) :=
  G.mp (swA_luk25 G (G.i v0 v2) v3 (G.i (G.i (G.i v0 v1) v2) v2)
    (G.i (G.i (G.i v0 v1) v2) v2) (Nat.le_refl _)) (swA_luk31 G v0 v2 v3 v1)

theorem swA_cB (a b c : Nat) :
    G.R (G.i (G.i a b) (G.i (G.i b c) (G.i a c))) :=
  G.mp (swA_luk32 G a c b (G.i (G.i b c) (G.i a c)))
    (swA_luk25 G a c b b (Nat.le_refl _))

private theorem swA_cPeirce (a b : Nat) : G.R (G.i (G.i (G.i a b) a) a) :=
  G.mp (swA_luk30 G a a b) (swA_cId G a)

theorem swA_cK (a b : Nat) : G.R (G.i a (G.i b a)) :=
  G.mp (swA_luk10 G (G.i (0) b) a (G.i b a)) (swA_luk10 G
    (0) b a)

theorem swA_cComp {a b c : Nat} (hab : G.R (G.i a b)) (hbc : G.R
    (G.i b c)) :
    G.R (G.i a c) :=
  G.mp (G.mp (swA_cB G a b c) hab) hbc

private theorem swA_cSwap (a b c : Nat) :
    G.R (G.i (G.i a (G.i b c)) (G.i b (G.i a c))) :=
  swA_cComp G (swA_cB G a (G.i b c) c) (G.mp (swA_cB G b (G.i
    (G.i b c) c) (G.i a c)) (swA_luk29 G b c))

theorem swA_cB' (a b c : Nat) :
    G.R (G.i (G.i b c) (G.i (G.i a b) (G.i a c))) :=
  G.mp (swA_cSwap G (G.i a b) (G.i b c) (G.i a c)) (swA_cB G a b c)

theorem unrestricted (a d h u : Nat) : G.R (G.i (G.i (G.i a u) d) (G.i (G.i d a) (G.i h a))) := by

  have hpeirK : G.R (G.i (G.i (G.i a u) a) (G.i h a)) :=
    swA_cComp G (swA_cPeirce G a u) (swA_cK G a h)
  have hstep :
    G.R (G.i (G.i (G.i d a) (G.i (G.i a u) a)) (G.i (G.i d a)
    (G.i h a))) :=
    G.mp (swA_cB' G (G.i d a) (G.i (G.i a u) a) (G.i h a)) hpeirK
  exact swA_cComp G (swA_cB G (G.i a u) d a) hstep


end Hilbert

def rawHilbert : Hilbert :=
  ⟨Proof raw,I,pa_left_le_cISw,pa_right_le_cISw,.zero,Proof.mp,Proof.a7⟩

theorem rawA7 (a d h u : Nat) : Proof raw (cAxA7SwA a d h u) :=
  rawHilbert.unrestricted a d h u

/-- Lift an arbitrary A7, with no ordering of d and u. This permits changing
    the pairing convention by an involution that need not preserve order. -/
theorem makeA7 (a d h u : Nat) : Makes raw (raw.a7 a d h u) :=
  complete raw (rawA7 a d h u)

#print axioms ChimeCmd.makeA7
end ChimeCmd
