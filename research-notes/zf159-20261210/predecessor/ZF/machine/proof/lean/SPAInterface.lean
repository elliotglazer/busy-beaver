/- Interfaces for Hilbert translations in arbitrary models of PA. -/
import Cryptids.Semantics.PA.Zf173.CEnumSoundnessBase
import Cryptids.Semantics.PA.Zf173.InternalCGB2HilbertBase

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

structure CodeKit (M : Type) [PAStructure M] [PAModel M] where
  clean : PAM M → Prop
  nf : PAM M → PAM M → Prop
  depth : PAM M → PAM M
  ren : PAM M → PAM M → PAM M → PAM M
  defClean : ∀ {k : ℕ} {a : (Fin k → PAM M) → PAM M}, PAFunN k a → PADefN k (fun xs => clean (a xs))
  defNf : ∀ {k : ℕ} {v a : (Fin k → PAM M) → PAM M}, PAFunN k v → PAFunN k a →
    PADefN k (fun xs => nf (v xs) (a xs))
  defDepth : ∀ {k : ℕ} {a : (Fin k → PAM M) → PAM M}, PAFunN k a → PAFunN k (fun xs => depth (a xs))
  defRen : ∀ {k : ℕ} {x t a : (Fin k → PAM M) → PAM M}, PAFunN k x → PAFunN k t → PAFunN k a →
    PAFunN k (fun xs => ren (x xs) (t xs) (a xs))
  cleanSmall : ∀ {a}, a < 4 → (clean a ↔ a = 0 ∨ a = cFA (PAM M))
  cleanI : ∀ a b, clean (cIA (PAM M) a b) ↔ clean a ∧ clean b
  cleanQ : ∀ x a, clean (cQA (PAM M) x a) ↔ clean a
  cleanM : ∀ a b, clean (cMA (PAM M) a b) ↔ a ≠ b
  cleanE : ∀ a b, ¬ clean (cEA (PAM M) a b)
  nfSmall : ∀ v {a}, a < 4 → nf v a
  nfI : ∀ v a b, nf v (cIA (PAM M) a b) ↔ nf v a ∧ nf v b
  nfQ : ∀ v x a, nf v (cQA (PAM M) x a) ↔ v = x ∨ nf v a
  nfM : ∀ v a b, nf v (cMA (PAM M) a b) ↔ v ≠ a ∧ v ≠ b
  depthI : ∀ a b, depth (cIA (PAM M) a b) = depth a + depth b + 1
  depthQ : ∀ x a, depth (cQA (PAM M) x a) = depth a + 1
  depthM : ∀ a b, depth (cMA (PAM M) a b) = 0
  renSmall : ∀ x t {a}, a < 4 → ren x t a = a
  renI : ∀ x t a b, ren x t (cIA (PAM M) a b) = cIA (PAM M) (ren x t a) (ren x t b)
  renQ : ∀ x t z a, ren x t (cQA (PAM M) z a) =
    if z = x then cQA (PAM M) z a else cQA (PAM M) z (ren x t a)
  renM : ∀ x t a b, ren x t (cMA (PAM M) a b) =
    cMA (PAM M) (if a = x then t else a) (if b = x then t else b)

structure Tag (f : A → A) : Prop where
  defF : ∀ {k : ℕ} {a : (Fin k → A) → A}, PAFunN k a → PAFunN k (fun xs => f (a xs))
  inj : Function.Injective f
  not13 : ∀ a, f a ≠ 1 ∧ f a ≠ 3
  f0 : f 0 = 0
  f1 : f 1 = cQ 3 cF
  f2 : f cF = cF
  f3 : f 3 = cQ 3 0
  fi : ∀ a b, f (cI a b) = cI (f a) (f b)
  fq : ∀ x a, f (cQ x a) = cQ (f x) (f a)
  fm : ∀ a b, a ≠ b → f (cM a b) = cM (f a) (f b)
  diag : ∀ a, f (cM a a) = cQ 3 (cI (cM 1 (f a)) (cM 1 (f a)))
  fe : ∀ a b, f (cE a b) = cQ 3
    (cI (cQ 1 (cI (cM 1 (f b)) (cM 1 (f a)))) (cI (cQ 1 (cI (cM (f b) 1) (cM (f a) 1))) cF))

structure Rules (P : A → Prop) : Prop where
  defP : ∀ {k : ℕ} {a : (Fin k → A) → A}, PAFunN k a → PADefN k (fun xs => P (a xs))
  ax0 : P 0
  axA16 : ∀ a d h, P (cAxA16A A a d h)
  axA2 : ∀ d h, P (cAxA2A A d h)
  axA7 : ∀ a d h u, u ≤ d → P (cAxA7A A a d h u)
  axG : ∀ a d h, a ≠ d → a ≠ h → P (cAxGA A a d h)
  mp : ∀ {a b}, P (cI a b) → P a → P b
  gen : ∀ d {a}, P a → P (cQ d a)

def Fresh (P : A → Prop) := ∀ a, P (cI a (cQ a a))
def SwapQ (P : A → Prop) := ∀ a d h, P (cAxA5'A A a d h)

/-- Induction only into a definable closed set. No external proof-tree induction. -/
def Induction (P : A → Prop) (extra : (A → Prop) → Prop) : Prop :=
  ∀ (Q : A → Prop), Rules Q → extra Q → ∀ a, P a → Q a

end SPA
