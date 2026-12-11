/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Incorporates and adapts parts of CGB2Core.lean.
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the donor file LICENSE.
Changes include the replacement of the A5′ scheme by self-indexed freshness.
-/
import SPAInterface
noncomputable section
namespace SPA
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

variable {P : PAM M → Prop} (rul : Rules P)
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

/-- Ex falso `cF → x` from `A16` (instantiated at the theorem `T := cF → cF`). -/
theorem s_cExFalso (x : A) : P (cI cF x) := by
  let T := cI cF cF
  have h1 : P (cI (cI (cQ 0 x) cF) T) := rul.mp (s_cK rul T _) (s_cId rul cF)
  have h2 : P (cI (cI (cQ 0 T) cF) x) :=
    rul.mp (rul.axA16 x T 0) (rul.gen 0 h1)
  exact s_cComp rul (s_cK rul cF (cQ 0 T)) h2

theorem s_cDne (x : A) : P (cI (cI (cI x cF) cF) x) :=
  s_cComp rul (rul.mp (s_cB' rul (cI x cF) cF x) (s_cExFalso rul x)) (s_cPeirce rul x cF)

abbrev Ctx (P : A → Prop) (L : List A) (φ : A) : Prop := P (cImpListP L φ)

theorem Ctx_of_proof {L : List A} {φ : A} (h : P φ) : Ctx P L φ := by
  induction L with
  | nil => exact h
  | cons a _ ih => exact rul.mp (s_cK rul _ a) ih

theorem Ctx_head (a : A) (L : List A) : Ctx P (a :: L) a := by
  induction L with
  | nil => exact s_cId rul a
  | cons b L ih => exact rul.mp (s_cSwap rul b a (cImpListP L a)) (rul.mp (s_cK rul _ b) ih)

theorem Ctx_tail {a : A} {L : List A} {φ : A} (h : Ctx P L φ) :
    Ctx P (a :: L) φ :=
  rul.mp (s_cK rul _ a) h

theorem Ctx_mem {L : List A} {φ : A} (h : φ ∈ L) : Ctx P L φ := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    cases h with
    | head => exact Ctx_head rul φ L
    | tail _ hmem => exact Ctx_tail rul (ih hmem)

private theorem SImpList_mp (L : List A) (a b : A) :
    P (cI (cImpListP L (cI a b)) (cI (cImpListP L a) (cImpListP L b))) := by
  induction L with
  | nil => exact s_cId rul (cI a b)
  | cons y L ih =>
    exact s_cComp rul (rul.mp (s_cB' rul y _ _) ih) (s_cS rul y (cImpListP L a) (cImpListP L b))

theorem Ctx_mp {L : List A} {a b : A} (h1 : Ctx P L (cI a b)) (h2 : Ctx P L a) :
    Ctx P L b :=
  rul.mp (rul.mp (SImpList_mp rul L a b) h1) h2

private theorem SImpList_push_in (a : A) (L : List A) (b : A) :
    P (cI (cI a (cImpListP L b)) (cImpListP L (cI a b))) := by
  induction L with
  | nil => exact s_cId rul (cI a b)
  | cons x L ih => exact s_cComp rul (s_cSwap rul a x (cImpListP L b)) (rul.mp (s_cB' rul x _ _) ih)

theorem Ctx_imp_intro {L : List A} {a b : A} (h : Ctx P (a :: L) b) :
    Ctx P L (cI a b) :=
  rul.mp (SImpList_push_in rul a L b) h

theorem Ctx_imp_elim {L : List A} {a b : A} (h : Ctx P L (cI a b)) :
    Ctx P (a :: L) b :=
  Ctx_mp rul (Ctx_tail rul h) (Ctx_head rul a L)

theorem Ctx_mono {L₁ L₂ : List A} {φ : A} (hsub : ∀ x ∈ L₁, x ∈ L₂) (h : Ctx P L₁ φ) :
    Ctx P L₂ φ := by
  induction L₁ generalizing φ with
  | nil => exact Ctx_of_proof rul h
  | cons a L₁ ih =>
    have h1 : Ctx P L₂ (cI a φ) :=
      ih (fun x hx => hsub x (List.Mem.tail a hx)) (Ctx_imp_intro rul h)
    exact Ctx_mp rul h1 (Ctx_mem rul (hsub a (List.Mem.head _)))


/-- Double-negation introduction `x → ¬¬x`. -/
theorem s_cDni (x : A) : P (cI x (cI (cI x cF) cF)) := s_luk29 rul x cF

/-! ## 4. Quantifier, Equality, and `G` Hilbert Completeness -/

/-! ### 4.1 Quantifier basics from `A16`, `fresh`, `A2` -/

set_option linter.unusedSectionVars false in
theorem s_cAxA16 (a d h : A) :
    P (cI (cQ d (cI (cI (cQ d a) cF) h)) (cI (cI (cQ d h) cF) a)) :=
  rul.axA16 a h d

theorem s_cAxA6 (d h : A) : P (cI (cI (cQ d (cI (cQ d h) cF)) cF) h) :=
  rul.mp (s_cAxA16 rul h d (cI (cQ d h) cF)) (rul.gen d (s_cId rul (cI (cQ d h) cF)))

theorem s_cRM (d X Y : A) (hXY : P (cI X Y)) : P (cI (cQ d X) (cQ d Y)) := by
  let arg := cI (cQ d X) cF
  have hst1 : P (cI (cI (cQ d arg) cF) Y) := s_cComp rul (s_cAxA6 rul d X) hXY
  have hcontra : P (cI (cI (cQ d Y) cF) arg) :=
    rul.mp (s_cAxA16 rul arg d Y) (rul.gen d hst1)
  refine @Ctx_imp_intro M _ _ P rul [] _ _ (Ctx_mp rul (Ctx_of_proof rul (s_cDne rul (cQ d Y)))
    (Ctx_imp_intro rul ?_))
  exact Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul hcontra) (Ctx_head rul _ _))
    (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _)))

theorem s_cAxA1 (a d h : A) : P (cI (cQ d a) (cI (cQ d (cI a h)) (cQ d h))) := by
  let arg := cI (cQ d a) (cI (cQ d (cI a h)) cF)
  have ht1 : P (cI (cI a cF) (cQ d (cI (cQ d a) cF))) := by
    refine @Ctx_imp_intro M _ _ P rul [] _ _ (Ctx_mp rul (Ctx_of_proof rul (s_cDne rul _))
      (Ctx_imp_intro rul ?_))
    exact Ctx_mp rul (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _)))
      (Ctx_mp rul (Ctx_of_proof rul (s_cAxA6 rul d a)) (Ctx_head rul _ _))
  have hrm1 : P (cI (cQ d (cI (cQ d a) cF)) (cQ d arg)) := by
    refine s_cRM rul d (cI (cQ d a) cF) arg ?_
    refine @Ctx_imp_intro M _ _ P rul [] _ _ (Ctx_imp_intro rul (Ctx_imp_intro rul ?_))
    exact Ctx_mp rul (a := cQ d a) (Ctx_mem rul (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _)))
  have hbr1 : P (cI (cI a cF) (cQ d arg)) := s_cComp rul ht1 hrm1
  have ht3 : P (cI (cI (cI a h) cF) (cQ d (cI (cQ d (cI a h)) cF))) := by
    refine @Ctx_imp_intro M _ _ P rul [] _ _ (Ctx_mp rul (Ctx_of_proof rul (s_cDne rul _))
      (Ctx_imp_intro rul ?_))
    exact Ctx_mp rul (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _)))
      (Ctx_mp rul (Ctx_of_proof rul (s_cAxA6 rul d (cI a h))) (Ctx_head rul _ _))
  have hrm2 : P (cI (cQ d (cI (cQ d (cI a h)) cF)) (cQ d arg)) :=
    s_cRM rul d (cI (cQ d (cI a h)) cF) arg (s_cK rul (cI (cQ d (cI a h)) cF) (cQ d a))
  have hbr2 : P (cI (cI (cI a h) cF) (cQ d arg)) := s_cComp rul ht3 hrm2
  have hant : P (cI (cI (cQ d arg) cF) h) := by
    refine @Ctx_imp_intro M _ _ P rul [] _ _ ?_
    have ha : Ctx P [cI (cQ d arg) cF] a :=
      Ctx_mp rul (Ctx_of_proof rul (s_cDne rul a))
        (Ctx_imp_intro rul (Ctx_mp rul (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _)))
          (Ctx_mp rul (Ctx_of_proof rul hbr1) (Ctx_head rul _ _))))
    have hah : Ctx P [cI (cQ d arg) cF] (cI a h) :=
      Ctx_mp rul (Ctx_of_proof rul (s_cDne rul (cI a h)))
        (Ctx_imp_intro rul (Ctx_mp rul (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _)))
          (Ctx_mp rul (Ctx_of_proof rul hbr2) (Ctx_head rul _ _))))
    exact Ctx_mp rul hah ha
  have hr0 : P (cI (cI (cQ d h) cF) arg) :=
    rul.mp (s_cAxA16 rul arg d h) (rul.gen d hant)
  refine @Ctx_imp_intro M _ _ P rul [] _ _ (Ctx_imp_intro rul (Ctx_mp rul (Ctx_of_proof rul
    (s_cDne rul (cQ d h)))
    (Ctx_imp_intro rul ?_)))
  exact Ctx_mp rul
    (Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul hr0) (Ctx_head rul _ _))
      (Ctx_mem rul (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _)))

theorem s_cDomainD (x : A) : P (cI (cQ x cF) cF) :=
  s_cComp rul (s_cRM rul x cF (cE 0 x) (s_cExFalso rul (cE 0 x))) (rul.axA2 0 x)

/-! ### 4.2 Conjunction combinators (`cAnd a b := ¬(a → ¬b)`) -/


theorem s_cAnd_intro {L : List A} {a b : A}
    (ha : Ctx P L a) (hb : Ctx P L b) : Ctx P L (cAnd a b) :=
  Ctx_imp_intro rul (Ctx_mp rul (Ctx_mp rul (Ctx_head rul _ _) (Ctx_tail rul ha))
    (Ctx_tail rul hb))

theorem s_cAnd_left {L : List A} {a b : A} (h : Ctx P L (cAnd a b)) : Ctx P L a :=
  Ctx_mp rul (Ctx_of_proof rul (s_cDne rul a))
    (Ctx_imp_intro rul (Ctx_mp rul (Ctx_tail rul h)
      (Ctx_imp_intro rul (Ctx_mp rul (Ctx_of_proof rul (s_cExFalso rul (cI b cF)))
        (Ctx_mp rul (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _))) (Ctx_head rul _ _))))))

theorem s_cAnd_right {L : List A} {a b : A} (h : Ctx P L (cAnd a b)) : Ctx P L b :=
  Ctx_mp rul (Ctx_of_proof rul (s_cDne rul b))
    (Ctx_imp_intro rul (Ctx_mp rul (Ctx_tail rul h)
      (Ctx_imp_intro rul (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _))))))

theorem s_cAnd_elimL (a b : A) : P (cI (cAnd a b) a) :=
  @Ctx_imp_intro M _ _ P rul [] (cAnd a b) a (s_cAnd_left rul (b := b) (Ctx_head rul (cAnd a b) []))

theorem s_cAnd_elimR (a b : A) : P (cI (cAnd a b) b) :=
  @Ctx_imp_intro M _ _ P rul [] (cAnd a b) b (s_cAnd_right rul (a := a) (Ctx_head rul (cAnd a b) []))

theorem s_cAnd_intro2 (a b : A) : P (cI a (cI b (cAnd a b))) :=
  @Ctx_imp_intro M _ _ P rul [] a _ (Ctx_imp_intro rul (s_cAnd_intro rul
    (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _))) (Ctx_head rul b [a])))

/-! ### 4.3 Extraction of `VM`, `A34Q`, and `¬Core` from the gated `G` -/

theorem s_cVM (a d h : A) (had : a ≠ d) (hah : a ≠ h) :
    P (cI (cM d h) (cQ a (cM d h))) := by
  let VM := cVMQ a d h
  let R := cI (cA34Q a d h) (cCoreQ a d h)
  have hG : P (cI (cI VM R) cF) := rul.axG a d h had hah
  have h1 : P (cI (cI VM cF) (cI VM R)) := rul.mp (s_cB' rul VM cF R) (s_cExFalso rul R)
  exact rul.mp (s_cDne rul VM) (s_cComp rul h1 hG)

theorem s_cA34Q (a d h : A) (had : a ≠ d) (hah : a ≠ h) : P (cA34Q a d h) := by
  let VM := cVMQ a d h
  let aa := cA34Q a d h
  let H := cCoreQ a d h
  have hG : P (cI (cI VM (cI aa H)) cF) := rul.axG a d h had hah
  have h1 : P (cI (cI aa cF) (cI VM (cI aa H))) :=
    s_cComp rul (rul.mp (s_cB' rul aa cF H) (s_cExFalso rul H)) (s_cK rul (cI aa H) VM)
  exact rul.mp (s_cDne rul aa) (s_cComp rul h1 hG)

theorem s_cHull (a d h : A) (had : a ≠ d) (hah : a ≠ h) :
    P (cI (cCoreQ a d h) cF) := by
  let VM := cVMQ a d h
  let aa := cA34Q a d h
  let H := cCoreQ a d h
  have hG : P (cI (cI VM (cI aa H)) cF) := rul.axG a d h had hah
  have h1 : P (cI H (cI VM (cI aa H))) := s_cComp rul (s_cK rul H aa) (s_cK rul (cI aa H) VM)
  exact s_cComp rul h1 hG

/-! ### 4.4 Vacuous quantification for pure-`{M'}` codes -/

theorem s_cImp_vacQuant (v a b : A)
    (ha : P (cI a (cQ v a))) (hb : P (cI b (cQ v b))) :
    P (cI (cI a b) (cQ v (cI a b))) := by
  have hb_to : P (cI b (cQ v (cI a b))) :=
    s_cComp rul hb (s_cRM rul v b (cI a b) (s_cK rul b a))
  have hna_to : P (cI (cI a cF) (cQ v (cI a b))) := by
    have h1 := s_cComp rul (rul.mp (s_cB rul _ a cF) (s_cAxA6 rul v a))
      (s_cDne rul (cQ v (cI (cQ v a) cF)))
    have h2 := s_cComp rul (rul.mp (s_cB rul a (cQ v a) cF) ha)
      (rul.mp (s_cB' rul a cF b) (s_cExFalso rul b))
    exact s_cComp rul h1 (s_cRM rul v (cI (cQ v a) cF) (cI a b) h2)
  refine @Ctx_imp_intro M _ _ P rul [] _ _ (Ctx_mp rul (Ctx_of_proof rul (s_cDne rul (cQ v (cI a b))))
    (Ctx_imp_intro rul ?_))
  have hnb : Ctx P [cI (cQ v (cI a b)) cF, cI a b] (cI b cF) :=
    Ctx_imp_intro rul (Ctx_mp rul (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _)))
      (Ctx_mp rul (Ctx_of_proof rul hb_to) (Ctx_head rul b _)))
  have ha' : Ctx P [cI (cQ v (cI a b)) cF, cI a b] a :=
    Ctx_mp rul (Ctx_of_proof rul (s_cDne rul a))
      (Ctx_imp_intro rul (Ctx_mp rul (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _)))
        (Ctx_mp rul (Ctx_of_proof rul hna_to) (Ctx_head rul _ _))))
  exact Ctx_mp rul hnb (Ctx_mp rul (a := a) (Ctx_mem rul (List.Mem.tail _ (List.Mem.head _)))
    ha')


#print axioms s_cImp_vacQuant
#print axioms s_cHull
end SPA
