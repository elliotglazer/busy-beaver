module
public import PA196.Logic.Basic
public import M6.Logic.RestrictedImplication

/-!
Finite native/canonical K214 proof trees at identical natural-number conclusions.
The primitive leaves retain the accepted H5, both gate guards and the same core.
Only numeric definitions and arithmetic bounds are used from PA196.Logic.Basic.
No PA196.Logic.Derivation is a supplier. This module does not identify either
new helper type with a frozen Prov/BProv or a machine execution predicate.
-/

@[expose] public section
namespace K214.CalculusAdapter
set_option autoImplicit false

open PA196.Logic (wim wel wal weq wn wex head1 head2 head3 head4 head6 rho8
  eqVac memVac wim_bounds)

/-- Member-first notation, on the unchanged container-first numeric constructor. -/
def mem (x y : Nat) : Nat := wel y x

def subsetCode (a b c : Nat) : Nat := wal c (wim (wel a c) (wel b c))
def requestCode (b c p : Nat) : Nat := wal b (wim (wal b (wim (wel c b) p)) p)
def responseCode (a b c p : Nat) : Nat :=
  wal a (wim (subsetCode a b c) (requestCode b c p))
def closureCode (a b c p : Nat) : Nat :=
  wal b (wim (wel c b) (wn (wal a (wim (responseCode a b c p) p))))
/-- Literal NumericSeed core; neither gate transposes this argument tuple. -/
def coreCode (a b c p : Nat) : Nat :=
  wal c (wim (closureCode a b c p) (wn (requestCode b c p)))

def bundleCode (d v p : Nat) : Nat := wn (wim d (wim v p))
def nativeGate (a b c : Nat) : Nat :=
  bundleCode (eqVac a b c) (memVac a b c) (coreCode a b c c)
def canonicalGate (a b c : Nat) : Nat :=
  bundleCode (eqVac a b c) (memVac b a c) (coreCode a b c c)
def gateValue (a b c : Nat) : Nat :=
  if c = a ∨ c = b then 0 else nativeGate a b c

/-- Accepted source head 5 binds H and compares H with D. -/
def nativeHead5 (d h : Nat) : Nat := wex h (weq h d)
def canonicalHead1 (a b : Nat) : Nat := wex a (weq a b)
def canonicalHead2 (a b c : Nat) : Nat :=
  wim (wal a (wim b c)) (wim (wal a b) (wal a c))
def canonicalHead3 (a b c : Nat) : Nat :=
  wim (weq a b) (wim (mem c a) (mem c b))
def canonicalHead4 (a b c : Nat) : Nat :=
  wim (wal a (wal b c)) (wal b (wal a c))
def canonicalHead5 (a b c : Nat) : Nat :=
  wim (weq c a) (wim (mem c b) (mem a b))
def canonicalHead6 (a c : Nat) : Nat := wim (wex a (wal a c)) c

/-- Native finite proofs have no hypotheses, default-zero leaf or semantic oracle. -/
inductive NativeProof : Nat → Type where
  | mp {a b : Nat} : NativeProof (wim a b) → NativeProof a → NativeProof b
  | all (a : Nat) {b : Nat} : NativeProof b → NativeProof (wal a b)
  | h1 (d h : Nat) : NativeProof (head1 d h)
  | h2 (d a h : Nat) : NativeProof (head2 d a h)
  | h3 (h d a : Nat) : NativeProof (head3 h d a)
  | h4 (h d a : Nat) : NativeProof (head4 h d a)
  | h5 (d h : Nat) : NativeProof (nativeHead5 d h)
  | h6 (d a h : Nat) : NativeProof (head6 d a h)
  | r8 (a b c u : Nat) : u ≤ a → NativeProof (rho8 a b c u)
  | gate (a b c : Nat) : c ≠ a → c ≠ b → NativeProof (nativeGate a b c)

/-- The canonical presentation has the same numeric conclusions and no extra G row. -/
inductive CanonicalProof : Nat → Type where
  | mp {a b : Nat} : CanonicalProof (wim a b) → CanonicalProof a → CanonicalProof b
  | all (a : Nat) {b : Nat} : CanonicalProof b → CanonicalProof (wal a b)
  | r1 (a b : Nat) : CanonicalProof (canonicalHead1 a b)
  | r2 (a b c : Nat) : CanonicalProof (canonicalHead2 a b c)
  | r3 (a b c : Nat) : CanonicalProof (canonicalHead3 a b c)
  | r4 (a b c : Nat) : CanonicalProof (canonicalHead4 a b c)
  | r5 (a b c : Nat) : CanonicalProof (canonicalHead5 a b c)
  | r6 (a c : Nat) : CanonicalProof (canonicalHead6 a c)
  | r8 (a b c u : Nat) : u ≤ a → CanonicalProof (rho8 a b c u)
  | gate (a b c : Nat) : c ≠ a → c ≠ b → CanonicalProof (canonicalGate a b c)

/-- All fields are actual native constructors or arithmetic inequalities. -/
def nativeRules : M6.Logic.RestrictedImplication.Rules wim Nat.le NativeProof where
  mp := NativeProof.mp
  row := NativeProof.r8
  refl := Nat.le_refl
  boundLeft := fun {u a} b h => Nat.le_trans h (wim_bounds a b).1
  boundRight := fun {u b} a h => Nat.le_trans h (wim_bounds a b).2

/-- All fields are actual canonical constructors or arithmetic inequalities. -/
def canonicalRules : M6.Logic.RestrictedImplication.Rules wim Nat.le CanonicalProof where
  mp := CanonicalProof.mp
  row := CanonicalProof.r8
  refl := Nat.le_refl
  boundLeft := fun {u a} b h => Nat.le_trans h (wim_bounds a b).1
  boundRight := fun {u b} a h => Nat.le_trans h (wim_bounds a b).2

def canonicalH1 (d h : Nat) : CanonicalProof (head1 d h) := .r6 d h

/-- Zero is derived, even though it has an implication-code alias. -/
def nativeZero : NativeProof 0 := .r8 0 0 0 0 (Nat.le_refl 0)
def canonicalZero : CanonicalProof 0 := .r8 0 0 0 0 (Nat.le_refl 0)

section Propositional
variable {Proof : Nat → Type}

/-- A finite positional hypothesis reference, used only in the deduction helper. -/
inductive Hyp : List Nat → Nat → Type where
  | head (a : Nat) (xs : List Nat) : Hyp (a :: xs) a
  | tail (a : Nat) {xs : List Nat} {b : Nat} : Hyp xs b → Hyp (a :: xs) b

/-- Temporary propositional trees; there is deliberately no GEN constructor. -/
inductive ContextProof (Proof : Nat → Type) : List Nat → Nat → Type where
  | closed {xs : List Nat} {a : Nat} : Proof a → ContextProof Proof xs a
  | hyp {xs : List Nat} {a : Nat} : Hyp xs a → ContextProof Proof xs a
  | mp {xs : List Nat} {a b : Nat} :
      ContextProof Proof xs (wim a b) → ContextProof Proof xs a → ContextProof Proof xs b

/-- Identity expands to the derived K and S trees. -/
def selfImp (rules : M6.Logic.RestrictedImplication.Rules wim Nat.le Proof) (a : Nat) : Proof (wim a a) :=
  rules.mp
    (rules.mp (M6.Logic.RestrictedImplication.s rules a (wim a a) a) (M6.Logic.RestrictedImplication.k rules a (wim a a)))
    (M6.Logic.RestrictedImplication.k rules a a)

namespace ContextProof

def abstractHyp (rules : M6.Logic.RestrictedImplication.Rules wim Nat.le Proof) (a : Nat)
    {xs : List Nat} {b : Nat} : Hyp (a :: xs) b → ContextProof Proof xs (wim a b)
  | .head _ _ => .closed (selfImp rules a)
  | .tail _ h => .mp (.closed (M6.Logic.RestrictedImplication.k rules b a)) (.hyp h)

/-- Discharge one assumption using only K, S and MP. -/
def deduct (rules : M6.Logic.RestrictedImplication.Rules wim Nat.le Proof) (a : Nat)
    {xs : List Nat} {b : Nat} :
    ContextProof Proof (a :: xs) b → ContextProof Proof xs (wim a b)
  | .closed h => .mp (.closed (M6.Logic.RestrictedImplication.k rules b a)) (.closed h)
  | .hyp h => abstractHyp rules a h
  | .mp h₁ h₂ =>
      .mp (.mp (.closed (M6.Logic.RestrictedImplication.s rules a _ _)) (deduct rules a h₁)) (deduct rules a h₂)

/-- Empty-context evaluation consumes actual closed proofs at every leaf. -/
def close (rules : M6.Logic.RestrictedImplication.Rules wim Nat.le Proof) {a : Nat} :
    ContextProof Proof [] a → Proof a
  | .closed h => h
  | .hyp h => nomatch h
  | .mp h₁ h₂ => rules.mp (close rules h₁) (close rules h₂)

end ContextProof

/-- Explosion is paid by actual H1, K and S, not a new primitive row. -/
def exFalso (rules : M6.Logic.RestrictedImplication.Rules wim Nat.le Proof)
    (h1 : ∀ d h : Nat, Proof (head1 d h)) (p : Nat) : Proof (wim 1 p) :=
  let x := wal 0 (wn (wal 0 p))
  let e := wex 0 (wal 0 p)
  let hbe : Proof (wim 1 e) := M6.Logic.RestrictedImplication.k rules 1 x
  let hbea : Proof (wim 1 (wim e p)) :=
    rules.mp (M6.Logic.RestrictedImplication.k rules (wim e p) 1) (h1 0 p)
  rules.mp (rules.mp (M6.Logic.RestrictedImplication.s rules 1 e p) hbea) hbe

/-- The temporary assumption is discharged before returning a finite closed proof. -/
def dne (rules : M6.Logic.RestrictedImplication.Rules wim Nat.le Proof)
    (h1 : ∀ d h : Nat, Proof (head1 d h)) (p : Nat) : Proof (wim (wn (wn p)) p) :=
  let hp : ContextProof Proof [wn p, wn (wn p)] (wn p) :=
    .hyp (.head (wn p) [wn (wn p)])
  let hnp : ContextProof Proof [wn p, wn (wn p)] (wn (wn p)) :=
    .hyp (.tail (wn p) (.head (wn (wn p)) []))
  let hf : ContextProof Proof [wn p, wn (wn p)] 1 := .mp hnp hp
  let out : ContextProof Proof [wn p, wn (wn p)] p :=
    .mp (.closed (exFalso rules h1 p)) hf
  let conditional : ContextProof Proof [wn (wn p)] (wim (wn p) p) :=
    ContextProof.deduct rules (wn p) out
  let finish : ContextProof Proof [wn (wn p)] p :=
    .mp (.closed (M6.Logic.RestrictedImplication.peirce rules p 1)) conditional
  ContextProof.close rules (ContextProof.deduct rules (wn (wn p)) finish)

/-- Extract the first component of the exact negative bundle. -/
def bundleLeft (rules : M6.Logic.RestrictedImplication.Rules wim Nat.le Proof)
    (h1 : ∀ d h : Nat, Proof (head1 d h)) (d v p : Nat)
    (h : Proof (bundleCode d v p)) : Proof d :=
  let hd : ContextProof Proof [d, wn d] d := .hyp (.head d [wn d])
  let hn : ContextProof Proof [d, wn d] (wn d) := .hyp (.tail d (.head (wn d) []))
  let hf : ContextProof Proof [d, wn d] 1 := .mp hn hd
  let hrest : ContextProof Proof [d, wn d] (wim v p) :=
    .mp (.closed (exFalso rules h1 (wim v p))) hf
  let hbody : ContextProof Proof [wn d] (wim d (wim v p)) :=
    ContextProof.deduct rules d hrest
  let contra : ContextProof Proof [wn d] 1 := .mp (.closed h) hbody
  let nn : Proof (wn (wn d)) :=
    ContextProof.close rules (ContextProof.deduct rules (wn d) contra)
  rules.mp (dne rules h1 d) nn

/-- Extract only the second component, allowing the other core to remain different. -/
def bundleMiddle (rules : M6.Logic.RestrictedImplication.Rules wim Nat.le Proof)
    (h1 : ∀ d h : Nat, Proof (head1 d h)) (d v p : Nat)
    (h : Proof (bundleCode d v p)) : Proof v :=
  let hv : ContextProof Proof [v, d, wn v] v := .hyp (.head v [d, wn v])
  let hn : ContextProof Proof [v, d, wn v] (wn v) :=
    .hyp (.tail v (.tail d (.head (wn v) [])))
  let hf : ContextProof Proof [v, d, wn v] 1 := .mp hn hv
  let hp : ContextProof Proof [v, d, wn v] p :=
    .mp (.closed (exFalso rules h1 p)) hf
  let hvp : ContextProof Proof [d, wn v] (wim v p) := ContextProof.deduct rules v hp
  let hbody : ContextProof Proof [wn v] (wim d (wim v p)) :=
    ContextProof.deduct rules d hvp
  let contra : ContextProof Proof [wn v] 1 := .mp (.closed h) hbody
  let nn : Proof (wn (wn v)) :=
    ContextProof.close rules (ContextProof.deduct rules (wn v) contra)
  rules.mp (dne rules h1 v) nn

/-- Extract the negated core with no alpha or equality comparison. -/
def bundleNeg (rules : M6.Logic.RestrictedImplication.Rules wim Nat.le Proof) (d v p : Nat)
    (h : Proof (bundleCode d v p)) : Proof (wn p) :=
  let hp : ContextProof Proof [p] p := .hyp (.head p [])
  let hvp : ContextProof Proof [p] (wim v p) := .mp (.closed (M6.Logic.RestrictedImplication.k rules p v)) hp
  let hbody : ContextProof Proof [p] (wim d (wim v p)) :=
    .mp (.closed (M6.Logic.RestrictedImplication.k rules (wim v p) d)) hvp
  let contra : ContextProof Proof [p] 1 := .mp (.closed h) hbody
  ContextProof.close rules (ContextProof.deduct rules p contra)

/-- Assemble the same negative bundle from three actual closed finite proofs. -/
def bundleIntro (rules : M6.Logic.RestrictedImplication.Rules wim Nat.le Proof) (d v p : Nat)
    (hd : Proof d) (hv : Proof v) (hn : Proof (wn p)) : Proof (bundleCode d v p) :=
  let hbody : ContextProof Proof [wim d (wim v p)] (wim d (wim v p)) :=
    .hyp (.head (wim d (wim v p)) [])
  let hvp : ContextProof Proof [wim d (wim v p)] (wim v p) := .mp hbody (.closed hd)
  let hp : ContextProof Proof [wim d (wim v p)] p := .mp hvp (.closed hv)
  let hf : ContextProof Proof [wim d (wim v p)] 1 := .mp (.closed hn) hp
  ContextProof.close rules (ContextProof.deduct rules (wim d (wim v p)) hf)

end Propositional

/-- Two native gate leaves supply the canonical membership vacuity without moving KS. -/
def canonicalGateOfNative (a b c : Nat) (hca : c ≠ a) (hcb : c ≠ b) :
    NativeProof (canonicalGate a b c) :=
  let first := NativeProof.gate a b c hca hcb
  let second := NativeProof.gate b a c hcb hca
  bundleIntro nativeRules (eqVac a b c) (memVac b a c) (coreCode a b c c)
    (bundleLeft nativeRules NativeProof.h1 (eqVac a b c) (memVac a b c)
      (coreCode a b c c) first)
    (bundleMiddle nativeRules NativeProof.h1 (eqVac b a c) (memVac b a c)
      (coreCode b a c c) second)
    (bundleNeg nativeRules (eqVac a b c) (memVac a b c) (coreCode a b c c) first)

/-- The swapped canonical gate supplies only Vp(a,b,c); the first core is retained. -/
def nativeGateOfCanonical (a b c : Nat) (hca : c ≠ a) (hcb : c ≠ b) :
    CanonicalProof (nativeGate a b c) :=
  let first := CanonicalProof.gate a b c hca hcb
  let second := CanonicalProof.gate b a c hcb hca
  bundleIntro canonicalRules (eqVac a b c) (memVac a b c) (coreCode a b c c)
    (bundleLeft canonicalRules canonicalH1 (eqVac a b c) (memVac b a c)
      (coreCode a b c c) first)
    (bundleMiddle canonicalRules canonicalH1 (eqVac b a c) (memVac a b c)
      (coreCode b a c c) second)
    (bundleNeg canonicalRules (eqVac a b c) (memVac b a c) (coreCode a b c c) first)

/-- A proof-tree map preserving the identical natural-number conclusion. -/
def nativeToCanonical {n : Nat} : NativeProof n → CanonicalProof n
  | .mp h₁ h₂ => .mp (nativeToCanonical h₁) (nativeToCanonical h₂)
  | .all a h => .all a (nativeToCanonical h)
  | .h1 d h => .r6 d h
  | .h2 d a h => .r4 d a h
  | .h3 h d a =>
      canonicalRules.mp (M6.Logic.RestrictedImplication.exchange canonicalRules (weq h a) (wel h d) (wel a d))
        (CanonicalProof.r3 h a d)
  | .h4 h d a => .r5 d a h
  | .h5 d h => .r1 h d
  | .h6 d a h =>
      canonicalRules.mp
        (M6.Logic.RestrictedImplication.exchange canonicalRules (wal d (wim a h)) (wal d a) (wal d h))
        (CanonicalProof.r2 d a h)
  | .r8 a b c u h => .r8 a b c u h
  | .gate a b c hca hcb => nativeGateOfCanonical a b c hca hcb

/-- The reverse proof-tree map, again with no numeric formula recoding. -/
def canonicalToNative {n : Nat} : CanonicalProof n → NativeProof n
  | .mp h₁ h₂ => .mp (canonicalToNative h₁) (canonicalToNative h₂)
  | .all a h => .all a (canonicalToNative h)
  | .r1 a b => .h5 b a
  | .r2 a b c =>
      nativeRules.mp (M6.Logic.RestrictedImplication.exchange nativeRules (wal a b) (wal a (wim b c)) (wal a c))
        (NativeProof.h6 a b c)
  | .r3 a b c =>
      nativeRules.mp (M6.Logic.RestrictedImplication.exchange nativeRules (wel a c) (weq a b) (wel b c))
        (NativeProof.h3 a c b)
  | .r4 a b c => .h2 a b c
  | .r5 a b c => .h4 c a b
  | .r6 a c => .h1 a c
  | .r8 a b c u h => .r8 a b c u h
  | .gate a b c hca hcb => canonicalGateOfNative a b c hca hcb

/-- The actual collision branch uses the derived zero proof. -/
def nativeGateValue (a b c : Nat) : NativeProof (gateValue a b c) := by
  unfold gateValue
  split
  · exact nativeZero
  · rename_i h
    exact .gate a b c (fun hca => h (Or.inl hca)) (fun hcb => h (Or.inr hcb))

def canonicalGateValue (a b c : Nat) : CanonicalProof (gateValue a b c) :=
  nativeToCanonical (nativeGateValue a b c)

/-- A dependent finite packet contains a proof for every literal listed number. -/
inductive Proofs (Proof : Nat → Type) : List Nat → Type where
  | nil : Proofs Proof []
  | cons {a : Nat} {xs : List Nat} : Proof a → Proofs Proof xs → Proofs Proof (a :: xs)

namespace Proofs
variable {P Q : Nat → Type}
def map (f : ∀ {n : Nat}, P n → Q n) {xs : List Nat} : Proofs P xs → Proofs Q xs
  | .nil => .nil
  | .cons h hs => .cons (f h) (map f hs)
end Proofs

def nativeHeadStack (D H A d h : Nat) : List Nat :=
  [head6 D A H, nativeHead5 D H, head4 H D A, head3 H D A,
   head2 D A H, head1 D H, rho8 D A H d, wal d h]

/-- A real producer for the eight-row stack; GEN consumes the incoming closed proof. -/
def nativeHeadPacket (D H A d h : Nat) (hdom : d ≤ D) (hh : NativeProof h) :
    Proofs NativeProof (nativeHeadStack D H A d h) :=
  .cons (.h6 D A H) (.cons (.h5 D H) (.cons (.h4 H D A) (.cons (.h3 H D A)
    (.cons (.h2 D A H) (.cons (.h1 D H) (.cons (.r8 D A H d hdom)
      (.cons (.all d hh) .nil)))))))

/-- This consumer actually runs the finite adapter on each closed head proof. -/
def canonicalHeadPacket (D H A d h : Nat) (hdom : d ≤ D) (hh : NativeProof h) :
    Proofs CanonicalProof (nativeHeadStack D H A d h) :=
  Proofs.map nativeToCanonical (nativeHeadPacket D H A d h hdom hh)

theorem native_proved_iff_canonical_proved (n : Nat) :
    Nonempty (NativeProof n) ↔ Nonempty (CanonicalProof n) := by
  constructor
  · intro h
    cases h with
    | intro d => exact ⟨nativeToCanonical d⟩
  · intro h
    cases h with
    | intro d => exact ⟨canonicalToNative d⟩

end K214.CalculusAdapter
