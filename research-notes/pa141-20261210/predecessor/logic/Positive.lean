-- Adapted imports and namespace for the joint 147-state calculus, December 2026.
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ColBase

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.Vault

/-! ## 3. Constructive Łukasiewicz Propositional & Context Engine -/

-- The 35-step condensed detachment derivation (`gb2_luk1..32` below) encodes
-- Jan Łukasiewicz's (1948) single-axiom propositional proof following
-- Christoph Wernhard & Wolfgang Bibel (2023, *Investigations into Proof Structures*,
-- `arXiv:2304.12827`, `img4/gen_proptable_luk_02.tex`).
private theorem gb2_luk1 (v0 v1 v2 v3 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) (cI v3 v0))) :=
  CGB2Proof.axA7 v0 v2 v3 v1 h0

private theorem gb2_luk2 (v0 v1 v2 v3 v4 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI v1 v3)) (cI v4 (cI v1 v3))) :=
  CGB2Proof.mp (gb2_luk1 (cI v1 v3) v0 (cI (cI v0 v1) (cI v2 v1)) v4
    (Nat.le_trans (left_le_cI v0 v1) (left_le_cI _ _))) (gb2_luk1 v1 v3 v0 v2 h0)

private theorem gb2_luk3 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI (cI v3 v1) (cI v4 v1)))
      (cI v5 (cI (cI v3 v1) (cI v4 v1)))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI v3 v1) (cI v4 v1)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI v0 (cI v1 v2))) (gb2_luk2 v3 v1 v4 v2 v0 h0)

private theorem gb2_luk4 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v1) (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk3 (cI v1 0) v1 v2 (cI v1 v2) v3 v0 (right_le_cI v1 v2))
    (gb2_luk1 v1 0 (cI v1 v2) v3 (Nat.zero_le _))

private theorem gb2_luk5 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v0) (cI v2 v0)) :=
  CGB2Proof.mp (gb2_luk4 0 v0 v1 v2) CGB2Proof.ax0

private theorem gb2_luk6 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v1 v2)) (cI v3 (cI v1 v2))) :=
  CGB2Proof.mp (gb2_luk1 (cI v1 v2) v1 (cI v0 v1) v3 (right_le_cI v0 v1)) (gb2_luk5 v1 v2 v0)

private theorem gb2_luk7 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 v1)) (cI v4 (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 v1) (cI v1 v2) (cI v0 (cI v1 v2)) v4
    (right_le_cI v0 (cI v1 v2))) (gb2_luk6 v3 v1 v2 v0)

private theorem gb2_luk8 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI v2 v4))) (cI v5 (cI v3 (cI v2 v4)))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 (cI v2 v4)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI v0 (cI v1 v2))) (gb2_luk7 v3 v2 v4 v1 v0)

private theorem gb2_luk9 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk8 (cI v3 0) v1 v2 (cI (cI v1 v2) v3) v3 v0)
    (gb2_luk1 v3 0 (cI v1 v2) v2 (Nat.zero_le _))

private theorem gb2_luk10 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI v1 v2)) :=
  CGB2Proof.mp (gb2_luk9 0 v0 v1 v2) CGB2Proof.ax0

private theorem gb2_luk11 (v0 v1 v2 : Nat) :
    CGB2Proof (cI v0 (cI (cI v0 v1) (cI v2 v1))) :=
  CGB2Proof.mp (gb2_luk10 (cI v1 0) v0 (cI (cI v0 v1) (cI v2 v1)))
    (gb2_luk1 v1 0 v0 v2 (Nat.zero_le _))

private theorem gb2_luk12 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) (cI v3 v2)) v0) (cI v4 v0)) :=
  CGB2Proof.mp (gb2_luk1 v0 v1 (cI (cI (cI v0 v1) v2) (cI v3 v2)) v4
    (Nat.le_trans (Nat.le_trans (right_le_cI v0 v1) (left_le_cI _ _)) (left_le_cI _ _)))
    (gb2_luk11 (cI v0 v1) v2 v3)

private theorem gb2_luk13 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 (cI (cI (cI v1 v2) v3)
      (cI v4 v3)))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI (cI v1 v2) v3) (cI v4 v3)) v1 (cI v0 v1) v5
    (right_le_cI v0 v1)) (gb2_luk12 v1 v2 v3 v4 v0)

private theorem gb2_luk14 (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 v1)) (cI v6 (cI v5 v1))) :=
  CGB2Proof.mp (gb2_luk1 (cI v5 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))
    (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) v6
    (right_le_cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3)))) (gb2_luk13 v5 v1 v2 v3 v4 v0)

private theorem gb2_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))
      (cI v7 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))) (cI v1 v2) (cI v0 (cI v1 v2)) v7
    (right_le_cI v0 (cI v1 v2))) (gb2_luk14 v3 v2 v4 v5 v6 v1 v0)

private theorem gb2_luk16 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) (cI v3 v4)) (cI (cI (cI v2 v5) v4) (cI v3 v4)))) :=
  CGB2Proof.mp (gb2_luk15 (cI (cI v3 v4) 0) v1 v2 (cI (cI v1 v2) (cI v3 v4)) v5 v4 v3 v0)
    (gb2_luk1 (cI v3 v4) 0 (cI v1 v2) (cI (cI v2 v5) v4) (Nat.zero_le _))

private theorem gb2_luk17 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI (cI v1 v4) v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk16 0 v0 v1 v2 v3 v4) CGB2Proof.ax0

private theorem gb2_luk18 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI v0 v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk17 (cI v3 0) v0 (cI v0 v3) (cI v2 v3) v1)
    (gb2_luk1 v3 0 v0 v2 (Nat.zero_le _))

private theorem gb2_luk19 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI v0 (cI v1 v2)) (cI (cI (cI v0 v3) v2) (cI v1 v2))) :=
  CGB2Proof.mp (gb2_luk18 v0 v3 (cI (cI v0 v3) v2) (cI v1 v2)) (gb2_luk11 (cI v0 v3) v2 v1)

private theorem gb2_luk20 (v0 v1 v2 v3 v4 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v3) (cI v4 v0)) (cI (cI v2 v0) (cI v4 v0))) :=
  CGB2Proof.mp (gb2_luk19 (cI (cI v0 v1) v2) (cI v2 v0) (cI v4 v0) v3) (gb2_luk1 v0 v1 v2 v4 h0)

private theorem gb2_luk21 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI (cI (cI v1 v3) v0) v4))
      (cI v5 (cI (cI (cI v1 v3) v0) v4))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI (cI v1 v3) v0) v4) (cI v2 v1) (cI (cI v0 v1) (cI v2 v1)) v5
    (right_le_cI (cI v0 v1) (cI v2 v1))) (gb2_luk20 v1 v3 v0 v4 v2 h0)

private theorem gb2_luk22 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ cI v4 v2) (h1 : v5 ≤ v4) :
    CGB2Proof (cI v0 (cI (cI (cI (cI v1 v2) v3) (cI v4 v2)) (cI (cI (cI v2 v5) v4) (cI v1 v2)))) :=
  CGB2Proof.mp (gb2_luk21 (cI v4 v2) (cI v1 v2) (cI (cI v2 v5) v4) v3
    (cI (cI (cI v2 v5) v4) (cI v1 v2)) v0 h0)
    (gb2_luk21 v4 v2 v1 v5 (cI v1 v2) (cI (cI (cI v1 v2) v3) (cI v4 v2)) h1)

private theorem gb2_luk23 (v0 v1 v2 v3 v4 : Nat) (h0 : v2 ≤ cI v3 v1) (h1 : v4 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v3) (cI v0 v1))) :=
  CGB2Proof.mp (gb2_luk22 0 v0 v1 v2 v3 v4 h0 h1) CGB2Proof.ax0

private theorem gb2_luk24 (v0 v1 v2 v3 v4 : Nat) (h0 : v4 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v0) (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk17 (cI (cI v3 v1) 0) (cI v0 v1) (cI (cI v1 v4) v0) (cI v3 v1) v2)
    (gb2_luk23 v3 v1 0 v0 v4 (Nat.zero_le _) h0)

private theorem gb2_luk25 (v0 v1 v2 v3 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) v3) (cI (cI v3 v1) (cI v0 v1))) :=
  CGB2Proof.mp (gb2_luk24 v3 (cI v0 v1) (cI v0 v1) (cI v3 v1) v2 h0) (gb2_luk18 v3 (cI v0 v1) v0 v1)

private theorem gb2_luk26 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI v1 v1)) :=
  CGB2Proof.mp (gb2_luk6 (cI v1 0) v1 v1 v0) (gb2_luk5 v1 0 v1)

theorem gb2_cId (a : Nat) : CGB2Proof (cI a a) :=
  CGB2Proof.mp (gb2_luk26 0 a) CGB2Proof.ax0

private theorem gb2_luk28 (v0 v1 v2 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) v0)) :=
  CGB2Proof.mp (gb2_luk24 v2 v0 v0 (cI v2 v0) v1 h0) (gb2_cId (cI (cI v2 v0) v0))

private theorem gb2_luk29 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI (cI v0 v1) v1)) :=
  CGB2Proof.mp (gb2_luk10 (cI v1 0) v0 (cI (cI v0 v1) v1)) (gb2_luk28 v1 0 v0 (Nat.zero_le _))

private theorem gb2_luk30 (v0 v1 v2 : Nat) : CGB2Proof (cI (cI v0 v1) (cI (cI (cI v0 v2) v1) v1)) :=
  CGB2Proof.mp (gb2_luk18 v0 v2 (cI (cI v0 v2) v1) v1) (gb2_luk29 (cI v0 v2) v1)

private theorem gb2_luk31 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI (cI (cI v0 v3) v1) v1)) (cI (cI (cI v0 v3) v1) v1)) :=
  CGB2Proof.mp (gb2_luk30 (cI v0 v1) (cI (cI (cI v0 v3) v1) v1) v2) (gb2_luk30 v0 v1 v3)

private theorem gb2_luk32 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v2) v3) (cI (cI v0 v2) v3)) :=
  CGB2Proof.mp (gb2_luk25 (cI v0 v2) v3 (cI (cI (cI v0 v1) v2) v2)
    (cI (cI (cI v0 v1) v2) v2) (Nat.le_refl _)) (gb2_luk31 v0 v2 v3 v1)

theorem gb2_cB (a b c : Nat) : CGB2Proof (cI (cI a b) (cI (cI b c) (cI a c))) :=
  CGB2Proof.mp (gb2_luk32 a c b (cI (cI b c) (cI a c))) (gb2_luk25 a c b b (Nat.le_refl _))

theorem gb2_cPeirce (a b : Nat) : CGB2Proof (cI (cI (cI a b) a) a) :=
  CGB2Proof.mp (gb2_luk30 a a b) (gb2_cId a)

theorem gb2_cK (a b : Nat) : CGB2Proof (cI a (cI b a)) :=
  CGB2Proof.mp (gb2_luk10 (cI 0 b) a (cI b a)) (gb2_luk10 0 b a)

theorem gb2_cComp {a b c : Nat} (hab : CGB2Proof (cI a b)) (hbc : CGB2Proof (cI b c)) :
    CGB2Proof (cI a c) :=
  CGB2Proof.mp (CGB2Proof.mp (gb2_cB a b c) hab) hbc

theorem gb2_cSwap (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI b (cI a c))) :=
  gb2_cComp (gb2_cB a (cI b c) c) (CGB2Proof.mp (gb2_cB b (cI (cI b c) c) (cI a c)) (gb2_luk29 b c))

theorem gb2_cB' (a b c : Nat) : CGB2Proof (cI (cI b c) (cI (cI a b) (cI a c))) :=
  CGB2Proof.mp (gb2_cSwap (cI a b) (cI b c) (cI a c)) (gb2_cB a b c)

theorem gb2_cContr (a b : Nat) : CGB2Proof (cI (cI a (cI a b)) (cI a b)) :=
  gb2_cComp (CGB2Proof.mp
    (gb2_cB (cI (cI a b) a) a (cI a b)) (gb2_cPeirce a b)) (gb2_cPeirce (cI a b) a)

theorem gb2_cS (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI (cI a b) (cI a c))) :=
  gb2_cComp
    (CGB2Proof.mp (gb2_cB' a (cI b c) (cI (cI a b) (cI a c))) (gb2_cB' a b c))
    (gb2_cComp (gb2_cSwap a (cI a b) (cI a c))
      (CGB2Proof.mp (gb2_cB' (cI a b) (cI a (cI a c)) (cI a c)) (gb2_cContr a c)))


end ConjectureMachines.Zf173.Logic.Vault
