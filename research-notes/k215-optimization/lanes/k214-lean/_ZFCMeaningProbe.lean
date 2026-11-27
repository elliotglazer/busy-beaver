module
public import Std

/- Definition-only port of the pinned ProveIt endpoint language.
The mathematical declarations below are literal source excerpts.
Only the module header, source-location comments and namespace wrappers are new.
This file contains no endpoint theorem or admitted proof. -/

@[expose] public section
namespace SetTheory

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:89-102
inductive Form : Type
  | fMem : Nat → Nat → Form
  | fEq  : Nat → Nat → Form
  | fBot : Form
  | fImp : Form → Form → Form
  | fAnd : Form → Form → Form
  | fOr  : Form → Form → Form
  | fAll : Form → Form
  | fEx  : Form → Form
  deriving Repr, DecidableEq

open Form

def fIff (a b : Form) : Form := fAnd (fImp a b) (fImp b a)

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:106-118
def up (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => r k + 1

def rename (r : Nat → Nat) : Form → Form
  | fMem i j => fMem (r i) (r j)
  | fEq i j  => fEq (r i) (r j)
  | fBot     => fBot
  | fImp a b => fImp (rename r a) (rename r b)
  | fAnd a b => fAnd (rename r a) (rename r b)
  | fOr a b  => fOr (rename r a) (rename r b)
  | fAll a   => fAll (rename (up r) a)
  | fEx a    => fEx (rename (up r) a)

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:121-123
def inst (k : Nat) : Nat → Nat
  | 0 => k
  | m+1 => m

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:236-244
def bound : Form → Nat
  | fMem i j => (i+1) + (j+1)
  | fEq i j  => (i+1) + (j+1)
  | fBot     => 0
  | fImp a b => bound a + bound b
  | fAnd a b => bound a + bound b
  | fOr a b  => bound a + bound b
  | fAll a   => bound a
  | fEx a    => bound a

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:344-346
def closeN : Nat → Form → Form
  | 0, f => f
  | k+1, f => closeN k (fAll f)

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:361-361
def sealF (f : Form) : Form := closeN (bound f) f

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Calculus.lean:33-55
inductive Prov : List Form → Form → Prop
  | P_ass    : ∀ G a, a ∈ G → Prov G a
  | P_impI   : ∀ G a b, Prov (a :: G) b → Prov G (fImp a b)
  | P_impE   : ∀ G a b, Prov G (fImp a b) → Prov G a → Prov G b
  | P_botE   : ∀ G a, Prov G fBot → Prov G a
  | P_lem    : ∀ G a, Prov G (fOr a (fImp a fBot))
  | P_andI   : ∀ G a b, Prov G a → Prov G b → Prov G (fAnd a b)
  | P_andE1  : ∀ G a b, Prov G (fAnd a b) → Prov G a
  | P_andE2  : ∀ G a b, Prov G (fAnd a b) → Prov G b
  | P_orI1   : ∀ G a b, Prov G a → Prov G (fOr a b)
  | P_orI2   : ∀ G a b, Prov G b → Prov G (fOr a b)
  | P_orE    : ∀ G a b c, Prov G (fOr a b) → Prov (a :: G) c → Prov (b :: G) c →
               Prov G c
  | P_allI   : ∀ G a, Prov (G.map (rename Nat.succ)) a → Prov G (fAll a)
  | P_allE   : ∀ G a k, Prov G (fAll a) → Prov G (rename (inst k) a)
  | P_exI    : ∀ G a k, Prov G (rename (inst k) a) → Prov G (fEx a)
  | P_exE    : ∀ G a c, Prov G (fEx a) →
               Prov (a :: G.map (rename Nat.succ)) (rename Nat.succ c) → Prov G c
  | P_eqRefl : ∀ G k, Prov G (fEq k k)
  /-- Proper Leibniz: from `i = j` and `a[0:=i]` infer `a[0:=j]` (`a` is the
  property with a hole at de Bruijn 0). Gives symmetry/transitivity/congruence. -/
  | P_eqElim : ∀ G i j a,
      Prov G (fEq i j) → Prov G (rename (inst i) a) → Prov G (rename (inst j) a)

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Completeness.lean:308-309
def BProv (B : Form → Prop) (G : List Form) (phi : Form) : Prop :=
  ∃ Gb, (∀ x ∈ Gb, B x) ∧ Prov (Gb ++ G) phi

-- Literal source excerpt: SetTheory/ZF/Lean/ZF/Zf.lean:40-57
def rsep : Nat → Nat
  | 0 => 0
  | i+1 => i + 3

def rf1 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | j+2 => j + 3

def rf2 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | j+2 => j + 3

def ri : Nat → Nat
  | 0 => 1
  | 1 => 0
  | j+2 => j + 4

-- Literal source excerpt: SetTheory/ZF/Lean/ZF/Zf.lean:101-125
def Ext_form : Form :=
  fAll (fAll (fImp (fAll (fIff (fMem 0 2) (fMem 0 1))) (fEq 1 0)))
def Pair_form : Form :=
  fAll (fAll (fEx (fAll (fIff (fMem 0 1) (fOr (fEq 0 3) (fEq 0 2))))))
def Union_form : Form :=
  fAll (fEx (fAll (fIff (fMem 0 1) (fEx (fAnd (fMem 1 0) (fMem 0 3))))))
def Pow_form : Form :=
  fAll (fEx (fAll (fIff (fMem 0 1) (fAll (fImp (fMem 0 1) (fMem 0 3))))))
def Inf_form : Form :=
  fEx (fAnd
        (fEx (fAnd (fMem 0 1) (fAll (fImp (fMem 0 1) fBot))))
        (fAll (fImp (fMem 0 1)
                 (fEx (fAnd (fMem 0 2)
                         (fAll (fIff (fMem 0 1) (fOr (fMem 0 2) (fEq 0 2)))))))))
def Reg_form : Form :=
  fAll (fImp (fEx (fMem 0 1))
          (fEx (fAnd (fMem 0 1)
                  (fImp (fEx (fAnd (fMem 0 1) (fMem 0 2))) fBot))))
def Sep_form (phi : Form) : Form :=
  fAll (fEx (fAll (fIff (fMem 0 1) (fAnd (fMem 0 2) (rename rsep phi)))))
def Func_form (psi : Form) : Form :=
  fAll (fAll (fAll (fImp (fAnd (rename rf1 psi) (rename rf2 psi)) (fEq 1 0))))
def Image_form (psi : Form) : Form :=
  fAll (fEx (fAll (fIff (fMem 0 1) (fEx (fAnd (fMem 0 3) (rename ri psi))))))
def Repl_form (psi : Form) : Form := fImp (Func_form psi) (Image_form psi)

-- Literal source excerpt: SetTheory/ZF/Lean/ZF/Zf.lean:137-140
def ZFax_s (f : Form) : Prop :=
  f = sealF Ext_form ∨ f = sealF Reg_form ∨ f = sealF Pow_form ∨
  f = sealF Pair_form ∨ f = sealF Union_form ∨ f = sealF Inf_form ∨
  (∃ phi, f = sealF (Sep_form phi)) ∨ (∃ psi, f = sealF (Repl_form psi))

end SetTheory

namespace LeanProofs.BoundedZFCConsistency
open SetTheory
open SetTheory.Form

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:61-61
def fNot (a : Form) : Form := fImp a fBot

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:70-71
def Choice_nonempty : Form :=
  fAll (fImp (fMem 0 1) (fEx (fMem 0 1)))

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:78-80
def Choice_disjoint : Form :=
  fAll (fAll (fImp (fAnd (fAnd (fMem 1 2) (fMem 0 2)) (fNot (fEq 1 0)))
                   (fNot (fEx (fAnd (fMem 0 2) (fMem 0 1))))))

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:89-92
def Choice_selector : Form :=
  fAll (fImp (fMem 0 2)
          (fEx (fAnd (fAnd (fMem 0 1) (fMem 0 2))
                  (fAll (fImp (fAnd (fMem 0 2) (fMem 0 3)) (fEq 0 1))))))

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:96-97
def Choice_form : Form :=
  fAll (fImp (fAnd Choice_nonempty Choice_disjoint) (fEx Choice_selector))

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:188-188
def ZFCax_s (f : Form) : Prop := ZFax_s f ∨ f = sealF Choice_form

end LeanProofs.BoundedZFCConsistency

#print axioms SetTheory.Prov
#print axioms SetTheory.BProv
#print axioms LeanProofs.BoundedZFCConsistency.ZFCax_s
