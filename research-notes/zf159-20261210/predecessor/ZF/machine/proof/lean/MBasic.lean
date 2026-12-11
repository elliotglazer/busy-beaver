/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Incorporates and adapts parts of CGB2Core.lean.
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the donor file LICENSE.
Changes include using the Chime proof rules.
-/
import NPARules
noncomputable section
namespace Mid
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "cI" => cIA A
local notation "cQ" => cQA A
local notation "cE" => cEA A
local notation "cM" => cMA A
local notation "cF" => cFA A
local notation "cAnd" => cAndA
local notation "cCoreQ" => cCoreQA A
local notation "cHB" => cHBA A
local notation "cHS" => cHSA A
local notation "cHP" => cHPA A
local notation "cVMQ" => cVMQA A
local notation "cA34Q" => cA34QA A

variable {P : PAM M → Prop} (rul : NightPA.Rules P)
include rul

/-! ## 3. Constructive Łukasiewicz Propositional & Context Engine -/

-- The 35-step condensed detachment derivation (`s_luk1..32` below) encodes
-- Jan Łukasiewicz's (1948) single-axiom propositional proof following
-- Christoph Wernhard & Wolfgang Bibel (2023, *Investigations into Proof Structures*,
-- `arXiv:2304.12827`, `img4/gen_proptable_luk_02.tex`).
set_option linter.unusedSectionVars false in
private theorem s_luk1 (v0 v1 v2 v3 : A) (h0 : v1 ≤ v2) :
    P (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) (cI v3 v0))) :=
  rul.axA7 v0 v2 v3 v1 h0

private theorem s_luk2 (v0 v1 v2 v3 v4 : A) (h0 : v3 ≤ v0) :
    P (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI v1 v3)) (cI v4 (cI v1 v3))) :=
  rul.mp (s_luk1 rul (cI v1 v3) v0 (cI (cI v0 v1) (cI v2 v1)) v4
    (le_trans (left_le_cIP v0 v1) (left_le_cIP _ _))) (s_luk1 rul v1 v3 v0 v2 h0)

private theorem s_luk3 (v0 v1 v2 v3 v4 v5 : A) (h0 : v2 ≤ v3) :
    P (cI (cI (cI v0 (cI v1 v2)) (cI (cI v3 v1) (cI v4 v1)))
      (cI v5 (cI (cI v3 v1) (cI v4 v1)))) :=
  rul.mp (s_luk1 rul (cI (cI v3 v1) (cI v4 v1)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cIP v0 (cI v1 v2))) (s_luk2 rul v3 v1 v4 v2 v0 h0)

private theorem s_luk4 (v0 v1 v2 v3 : A) :
    P (cI v0 (cI (cI (cI v1 v2) v1) (cI v3 v1))) :=
  rul.mp (s_luk3 rul (cI v1 0) v1 v2 (cI v1 v2) v3 v0 (right_le_cIP v1 v2))
    (s_luk1 rul v1 0 (cI v1 v2) v3 (zero_le_pam _))

private theorem s_luk5 (v0 v1 v2 : A) :
    P (cI (cI (cI v0 v1) v0) (cI v2 v0)) :=
  rul.mp (s_luk4 rul 0 v0 v1 v2) rul.ax0

private theorem s_luk6 (v0 v1 v2 v3 : A) :
    P (cI (cI (cI v0 v1) (cI v1 v2)) (cI v3 (cI v1 v2))) :=
  rul.mp (s_luk1 rul (cI v1 v2) v1 (cI v0 v1) v3 (right_le_cIP v0 v1)) (s_luk5 rul v1 v2 v0)

private theorem s_luk7 (v0 v1 v2 v3 v4 : A) :
    P (cI (cI (cI v0 (cI v1 v2)) (cI v3 v1)) (cI v4 (cI v3 v1))) :=
  rul.mp (s_luk1 rul (cI v3 v1) (cI v1 v2) (cI v0 (cI v1 v2)) v4
    (right_le_cIP v0 (cI v1 v2))) (s_luk6 rul v3 v1 v2 v0)

private theorem s_luk8 (v0 v1 v2 v3 v4 v5 : A) :
    P (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI v2 v4))) (cI v5 (cI v3 (cI v2 v4)))) :=
  rul.mp (s_luk1 rul (cI v3 (cI v2 v4)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cIP v0 (cI v1 v2))) (s_luk7 rul v3 v2 v4 v1 v0)

private theorem s_luk9 (v0 v1 v2 v3 : A) :
    P (cI v0 (cI (cI (cI v1 v2) v3) (cI v2 v3))) :=
  rul.mp (s_luk8 rul (cI v3 0) v1 v2 (cI (cI v1 v2) v3) v3 v0)
    (s_luk1 rul v3 0 (cI v1 v2) v2 (zero_le_pam _))

private theorem s_luk10 (v0 v1 v2 : A) :
    P (cI (cI (cI v0 v1) v2) (cI v1 v2)) :=
  rul.mp (s_luk9 rul 0 v0 v1 v2) rul.ax0

private theorem s_luk11 (v0 v1 v2 : A) :
    P (cI v0 (cI (cI v0 v1) (cI v2 v1))) :=
  rul.mp (s_luk10 rul (cI v1 0) v0 (cI (cI v0 v1) (cI v2 v1)))
    (s_luk1 rul v1 0 v0 v2 (zero_le_pam _))

private theorem s_luk12 (v0 v1 v2 v3 v4 : A) :
    P (cI (cI (cI (cI (cI v0 v1) v2) (cI v3 v2)) v0) (cI v4 v0)) :=
  rul.mp (s_luk1 rul v0 v1 (cI (cI (cI v0 v1) v2) (cI v3 v2)) v4
    (le_trans (le_trans (right_le_cIP v0 v1) (left_le_cIP _ _)) (left_le_cIP _ _)))
    (s_luk11 rul (cI v0 v1) v2 v3)

private theorem s_luk13 (v0 v1 v2 v3 v4 v5 : A) :
    P (cI (cI (cI v0 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 (cI (cI (cI v1 v2) v3)
      (cI v4 v3)))) :=
  rul.mp (s_luk1 rul (cI (cI (cI v1 v2) v3) (cI v4 v3)) v1 (cI v0 v1) v5
    (right_le_cIP v0 v1)) (s_luk12 rul v1 v2 v3 v4 v0)

private theorem s_luk14 (v0 v1 v2 v3 v4 v5 v6 : A) :
    P (cI (cI (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 v1)) (cI v6 (cI v5 v1))) :=
  rul.mp (s_luk1 rul (cI v5 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))
    (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) v6
    (right_le_cIP v0 (cI (cI (cI v1 v2) v3) (cI v4 v3)))) (s_luk13 rul v5 v1 v2 v3 v4 v0)

private theorem s_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : A) :
    P (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))
      (cI v7 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))) :=
  rul.mp (s_luk1 rul (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))) (cI v1 v2) (cI v0 (cI v1 v2)) v7
    (right_le_cIP v0 (cI v1 v2))) (s_luk14 rul v3 v2 v4 v5 v6 v1 v0)

private theorem s_luk16 (v0 v1 v2 v3 v4 v5 : A) :
    P (cI v0 (cI (cI (cI v1 v2) (cI v3 v4)) (cI (cI (cI v2 v5) v4) (cI v3 v4)))) :=
  rul.mp (s_luk15 rul (cI (cI v3 v4) 0) v1 v2 (cI (cI v1 v2) (cI v3 v4)) v5 v4 v3 v0)
    (s_luk1 rul (cI v3 v4) 0 (cI v1 v2) (cI (cI v2 v5) v4) (zero_le_pam _))

private theorem s_luk17 (v0 v1 v2 v3 v4 : A) :
    P (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI (cI v1 v4) v3) (cI v2 v3))) :=
  rul.mp (s_luk16 rul 0 v0 v1 v2 v3 v4) rul.ax0

private theorem s_luk18 (v0 v1 v2 v3 : A) :
    P (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI v0 v3) (cI v2 v3))) :=
  rul.mp (s_luk17 rul (cI v3 0) v0 (cI v0 v3) (cI v2 v3) v1)
    (s_luk1 rul v3 0 v0 v2 (zero_le_pam _))

private theorem s_luk19 (v0 v1 v2 v3 : A) :
    P (cI (cI v0 (cI v1 v2)) (cI (cI (cI v0 v3) v2) (cI v1 v2))) :=
  rul.mp (s_luk18 rul v0 v3 (cI (cI v0 v3) v2) (cI v1 v2)) (s_luk11 rul (cI v0 v3) v2 v1)

private theorem s_luk20 (v0 v1 v2 v3 v4 : A) (h0 : v1 ≤ v2) :
    P (cI (cI (cI (cI (cI v0 v1) v2) v3) (cI v4 v0)) (cI (cI v2 v0) (cI v4 v0))) :=
  rul.mp (s_luk19 rul (cI (cI v0 v1) v2) (cI v2 v0) (cI v4 v0) v3) (s_luk1 rul v0 v1 v2 v4 h0)

private theorem s_luk21 (v0 v1 v2 v3 v4 v5 : A) (h0 : v3 ≤ v0) :
    P (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI (cI (cI v1 v3) v0) v4))
      (cI v5 (cI (cI (cI v1 v3) v0) v4))) :=
  rul.mp (s_luk1 rul (cI (cI (cI v1 v3) v0) v4) (cI v2 v1) (cI (cI v0 v1) (cI v2 v1)) v5
    (right_le_cIP (cI v0 v1) (cI v2 v1))) (s_luk20 rul v1 v3 v0 v4 v2 h0)

private theorem s_luk22 (v0 v1 v2 v3 v4 v5 : A) (h0 : v3 ≤ cI v4 v2) (h1 : v5 ≤ v4) :
    P (cI v0 (cI (cI (cI (cI v1 v2) v3) (cI v4 v2)) (cI (cI (cI v2 v5) v4) (cI v1 v2)))) :=
  rul.mp (s_luk21 rul (cI v4 v2) (cI v1 v2) (cI (cI v2 v5) v4) v3
    (cI (cI (cI v2 v5) v4) (cI v1 v2)) v0 h0)
    (s_luk21 rul v4 v2 v1 v5 (cI v1 v2) (cI (cI (cI v1 v2) v3) (cI v4 v2)) h1)

private theorem s_luk23 (v0 v1 v2 v3 v4 : A) (h0 : v2 ≤ cI v3 v1) (h1 : v4 ≤ v3) :
    P (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v3) (cI v0 v1))) :=
  rul.mp (s_luk22 rul 0 v0 v1 v2 v3 v4 h0 h1) rul.ax0

private theorem s_luk24 (v0 v1 v2 v3 v4 : A) (h0 : v4 ≤ v0) :
    P (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v0) (cI v3 v1))) :=
  rul.mp (s_luk17 rul (cI (cI v3 v1) 0) (cI v0 v1) (cI (cI v1 v4) v0) (cI v3 v1) v2)
    (s_luk23 rul v3 v1 0 v0 v4 (zero_le_pam _) h0)

private theorem s_luk25 (v0 v1 v2 v3 : A) (h0 : v2 ≤ v3) :
    P (cI (cI (cI (cI v0 v1) v2) v3) (cI (cI v3 v1) (cI v0 v1))) :=
  rul.mp (s_luk24 rul v3 (cI v0 v1) (cI v0 v1) (cI v3 v1) v2 h0) (s_luk18 rul v3 (cI v0 v1) v0 v1)

private theorem s_luk26 (v0 v1 : A) : P (cI v0 (cI v1 v1)) :=
  rul.mp (s_luk6 rul (cI v1 0) v1 v1 v0) (s_luk5 rul v1 0 v1)

theorem s_cId (a : A) : P (cI a a) :=
  rul.mp (s_luk26 rul 0 a) rul.ax0

private theorem s_luk28 (v0 v1 v2 : A) (h0 : v1 ≤ v2) :
    P (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) v0)) :=
  rul.mp (s_luk24 rul v2 v0 v0 (cI v2 v0) v1 h0) (s_cId rul (cI (cI v2 v0) v0))

private theorem s_luk29 (v0 v1 : A) : P (cI v0 (cI (cI v0 v1) v1)) :=
  rul.mp (s_luk10 rul (cI v1 0) v0 (cI (cI v0 v1) v1)) (s_luk28 rul v1 0 v0 (zero_le_pam _))

private theorem s_luk30 (v0 v1 v2 : A) : P (cI (cI v0 v1) (cI (cI (cI v0 v2) v1) v1)) :=
  rul.mp (s_luk18 rul v0 v2 (cI (cI v0 v2) v1) v1) (s_luk29 rul (cI v0 v2) v1)

private theorem s_luk31 (v0 v1 v2 v3 : A) :
    P (cI (cI (cI (cI v0 v1) v2) (cI (cI (cI v0 v3) v1) v1)) (cI (cI (cI v0 v3) v1) v1)) :=
  rul.mp (s_luk30 rul (cI v0 v1) (cI (cI (cI v0 v3) v1) v1) v2) (s_luk30 rul v0 v1 v3)

private theorem s_luk32 (v0 v1 v2 v3 : A) :
    P (cI (cI (cI (cI (cI v0 v1) v2) v2) v3) (cI (cI v0 v2) v3)) :=
  rul.mp (s_luk25 rul (cI v0 v2) v3 (cI (cI (cI v0 v1) v2) v2)
    (cI (cI (cI v0 v1) v2) v2) (le_rfl)) (s_luk31 rul v0 v2 v3 v1)

theorem s_cB (a b c : A) : P (cI (cI a b) (cI (cI b c) (cI a c))) :=
  rul.mp (s_luk32 rul a c b (cI (cI b c) (cI a c))) (s_luk25 rul a c b b (le_rfl))

theorem s_cPeirce (a b : A) : P (cI (cI (cI a b) a) a) :=
  rul.mp (s_luk30 rul a a b) (s_cId rul a)

theorem s_cK (a b : A) : P (cI a (cI b a)) :=
  rul.mp (s_luk10 rul (cI 0 b) a (cI b a)) (s_luk10 rul 0 b a)

theorem s_cComp {a b c : A} (hab : P (cI a b)) (hbc : P (cI b c)) :
    P (cI a c) :=
  rul.mp (rul.mp (s_cB rul a b c) hab) hbc

theorem s_cSwap (a b c : A) : P (cI (cI a (cI b c)) (cI b (cI a c))) :=
  s_cComp rul (s_cB rul a (cI b c) c) (rul.mp (s_cB rul b (cI (cI b c) c) (cI a c)) (s_luk29 rul b c))

theorem s_cB' (a b c : A) : P (cI (cI b c) (cI (cI a b) (cI a c))) :=
  rul.mp (s_cSwap rul (cI a b) (cI b c) (cI a c)) (s_cB rul a b c)

theorem s_cContr (a b : A) : P (cI (cI a (cI a b)) (cI a b)) :=
  s_cComp rul (rul.mp
    (s_cB rul (cI (cI a b) a) a (cI a b)) (s_cPeirce rul a b)) (s_cPeirce rul (cI a b) a)

theorem s_cS (a b c : A) : P (cI (cI a (cI b c)) (cI (cI a b) (cI a c))) :=
  s_cComp rul
    (rul.mp (s_cB' rul a (cI b c) (cI (cI a b) (cI a c))) (s_cB' rul a b c))
    (s_cComp rul (s_cSwap rul a (cI a b) (cI a c))
      (rul.mp (s_cB' rul (cI a b) (cI a (cI a c)) (cI a c)) (s_cContr rul a c)))


omit rul in
def botCode (i : A) := cM i i
omit rul in
def negCode (i p : A) := cI p (botCode i)

theorem explode (i p : A) : P (cI (botCode i) p) := by
  have h : P (cI (cI (cQ i p) 0) 0) := rul.mp (s_cK rul _ _) rul.ax0
  have g : P (cI (negCode i (cQ i 0)) p) := rul.mp (rul.axA16 0 i p) (rul.gen i h)
  exact s_cComp rul (s_cK rul (botCode i) _) g

theorem dne (p : A) : P (cI (negCode 0 (negCode 0 p)) p) :=
  s_cComp rul (rul.mp (s_cB' rul (negCode 0 p) (botCode 0) p) (explode rul 0 p))
    (s_cPeirce rul p (botCode 0))

#print axioms s_cS
#print axioms explode
#print axioms dne
end Mid
