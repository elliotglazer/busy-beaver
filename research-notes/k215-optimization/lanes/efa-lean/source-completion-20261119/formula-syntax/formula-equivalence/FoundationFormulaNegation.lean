module
public import Champion.EFA303.Proof.FoundationFormulas
public import Champion.EFA303.Proof.NamedContextCongruence

/-!
Finite EFA1 proofs comparing readback with Foundation's actual NNF negation.
Every Foundation formula is covered. Negation preserves the exact free-name
list, so the recursive comparison uses the very same selected binder.
This source-only module has not been elaborated.
-/

public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Semiformula)
open EFA1.Proof.NamedContextCongruence

/-- Actual NNF negation preserves the free-name list, including multiplicity
and order. No semantic or encoded-image assumption is involved. -/
theorem foundation_fvarList_neg {n : Nat} (φ : FFormula n) :
    (Semiformula.neg φ).fvarList = φ.fvarList := by
  induction φ using Semiformula.rec' with
  | hverum => rfl
  | hfalsum => rfl
  | hrel n k r ts => rfl
  | hnrel n k r ts => rfl
  | hand n a b iha ihb => exact congrArg₂ List.append iha ihb
  | hor n a b iha ihb => exact congrArg₂ List.append iha ihb
  | hall n a ih => exact ih
  | hexs n a ih => exact ih

/-- The actual binder selector is unchanged by NNF negation of its body. -/
theorem binderName_neg {n : Nat} (names : Fin n → Nat) (body : FFormula (n + 1)) :
    binderName names (Semiformula.neg body) = binderName names body := by
  simp only [binderName, foundation_fvarList_neg]

/-- All recursive selected binders, not just the outer one, are retained. -/
theorem readBinderNames_neg {n : Nat} (names : Fin n → Nat) (φ : FFormula n) :
    readBinderNames names (Semiformula.neg φ) = readBinderNames names φ := by
  revert names
  induction φ using Semiformula.rec' with
  | hverum => intro names; rfl
  | hfalsum => intro names; rfl
  | hrel n k r ts => intro names; rfl
  | hnrel n k r ts => intro names; rfl
  | hand n a b iha ihb =>
      intro names
      exact congrArg₂ List.append (iha names) (ihb names)
  | hor n a b iha ihb =>
      intro names
      exact congrArg₂ List.append (iha names) (ihb names)
  | hall n a ih =>
      intro names
      simp only [Semiformula.neg, readBinderNames, binderName_neg, ih]
  | hexs n a ih =>
      intro names
      simp only [Semiformula.neg, readBinderNames, binderName_neg, ih]

/-- A finite K/S proof of double-negation introduction. -/
def doubleNegIntro (a : Formula) : Derivation (.imp a (EFA1.neg (EFA1.neg a))) :=
  compose (Derivation.k a (EFA1.neg a))
    (Derivation.mp (identity (EFA1.neg a))
      (Derivation.s (EFA1.neg a) a .falsum))

/-- A real implication proof is consumed contravariantly under frozen negation. -/
def negateImplication {a b : Formula} (p : Derivation (.imp a b)) :
    Derivation (.imp (EFA1.neg b) (EFA1.neg a)) :=
  impCongr b a .falsum .falsum p (identity .falsum)

/-- Recursive finite proofs in both directions for EVERY Foundation formula.
The only inputs are its bound-name vector and the formula itself. -/
def readFormula_neg {n : Nat} (names : Fin n → Nat) (φ : FFormula n) :
    Derivation (.imp (readFormula names (Semiformula.neg φ))
      (EFA1.neg (readFormula names φ))) ×
    Derivation (.imp (EFA1.neg (readFormula names φ))
      (readFormula names (Semiformula.neg φ))) := by
  revert names
  induction φ using Semiformula.rec' with
  | hverum =>
      intro names
      let top : Formula := .imp .falsum .falsum
      change Derivation (.imp .falsum (EFA1.neg top)) ×
        Derivation (.imp (EFA1.neg top) .falsum)
      exact ⟨Derivation.k .falsum top,
        Derivation.mp (identity .falsum) (doubleNegIntro top)⟩
  | hfalsum =>
      intro names
      exact ⟨identity (.imp .falsum .falsum), identity (.imp .falsum .falsum)⟩
  | hrel n k r ts =>
      intro names
      exact ⟨identity (EFA1.neg (readAtom names r ts)),
        identity (EFA1.neg (readAtom names r ts))⟩
  | hnrel n k r ts =>
      intro names
      exact ⟨doubleNegIntro (readAtom names r ts), Derivation.dne (readAtom names r ts)⟩
  | hand n a b iha ihb =>
      intro names
      let A := readFormula names a
      let B := readFormula names b
      let R := readFormula names (Semiformula.neg a)
      let S := readFormula names (Semiformula.neg b)
      let ha := iha names
      let hb := ihb names
      let middle : Formula := .imp A (EFA1.neg B)
      let forward : Derivation (.imp (.imp (EFA1.neg R) S) middle) :=
        impCongr (EFA1.neg R) A S (EFA1.neg B)
          (compose (doubleNegIntro A) (negateImplication ha.1)) hb.1
      let backward : Derivation (.imp middle (.imp (EFA1.neg R) S)) :=
        impCongr A (EFA1.neg R) (EFA1.neg B) S
          (compose (negateImplication ha.2) (Derivation.dne A)) hb.2
      change Derivation (.imp (.imp (EFA1.neg R) S)
          (EFA1.neg (EFA1.neg middle))) ×
        Derivation (.imp (EFA1.neg (EFA1.neg middle)) (.imp (EFA1.neg R) S))
      exact ⟨compose forward (doubleNegIntro middle),
        compose (Derivation.dne middle) backward⟩
  | hor n a b iha ihb =>
      intro names
      let A := readFormula names a
      let B := readFormula names b
      let R := readFormula names (Semiformula.neg a)
      let S := readFormula names (Semiformula.neg b)
      let ha := iha names
      let hb := ihb names
      let innerForward : Derivation
          (.imp (.imp R (EFA1.neg S)) (.imp (EFA1.neg A) B)) :=
        impCongr R (EFA1.neg A) (EFA1.neg S) B ha.2
          (compose (negateImplication hb.2) (Derivation.dne B))
      let innerBackward : Derivation
          (.imp (.imp (EFA1.neg A) B) (.imp R (EFA1.neg S))) :=
        impCongr (EFA1.neg A) R B (EFA1.neg S) ha.1
          (compose (doubleNegIntro B) (negateImplication hb.1))
      change Derivation (.imp (EFA1.neg (.imp R (EFA1.neg S)))
          (EFA1.neg (.imp (EFA1.neg A) B))) ×
        Derivation (.imp (EFA1.neg (.imp (EFA1.neg A) B))
          (EFA1.neg (.imp R (EFA1.neg S))))
      exact ⟨negateImplication innerBackward, negateImplication innerForward⟩
  | hall n a ih =>
      intro names
      let x := binderName names a
      let A := readFormula (x :> names) a
      let R := readFormula (x :> names) (Semiformula.neg a)
      let h := ih (x :> names)
      let bodyForward : Derivation (.imp (EFA1.neg R) A) :=
        compose (negateImplication h.2) (Derivation.dne A)
      let bodyBackward : Derivation (.imp A (EFA1.neg R)) :=
        compose (doubleNegIntro A) (negateImplication h.1)
      let liftedForward := allCongr x (EFA1.neg R) A bodyForward
      let liftedBackward := allCongr x A (EFA1.neg R) bodyBackward
      simp only [Semiformula.neg, readFormula, binderName_neg, EFA1.existsFormula]
      exact ⟨negateImplication liftedBackward, negateImplication liftedForward⟩
  | hexs n a ih =>
      intro names
      let x := binderName names a
      let A := readFormula (x :> names) a
      let R := readFormula (x :> names) (Semiformula.neg a)
      let h := ih (x :> names)
      let middle : Formula := .all x (EFA1.neg A)
      let forward : Derivation (.imp (.all x R) middle) :=
        allCongr x R (EFA1.neg A) h.1
      let backward : Derivation (.imp middle (.all x R)) :=
        allCongr x (EFA1.neg A) R h.2
      simp only [Semiformula.neg, readFormula, binderName_neg, EFA1.existsFormula]
      exact ⟨compose forward (doubleNegIntro middle),
        compose (Derivation.dne middle) backward⟩

/-- Consume the computed comparison on an actual finite theorem. -/
def negatedReadback {n : Nat} (names : Fin n → Nat) (φ : FFormula n)
    (p : Derivation (readFormula names (Semiformula.neg φ))) :
    Derivation (EFA1.neg (readFormula names φ)) :=
  Derivation.mp p (readFormula_neg names φ).1

/-- The reverse direction is also an actual finite proof transformation. -/
def readbackOfNegation {n : Nat} (names : Fin n → Nat) (φ : FFormula n)
    (p : Derivation (EFA1.neg (readFormula names φ))) :
    Derivation (readFormula names (Semiformula.neg φ)) :=
  Derivation.mp p (readFormula_neg names φ).2

/-- The readback of a complementary two-formula disjunction has a finite proof
for arbitrary Foundation formulas. This supplies the core LK identity instance. -/
def readFormula_complementary_or {n : Nat} (names : Fin n → Nat) (φ : FFormula n) :
    Derivation (readFormula names (.or φ (Semiformula.neg φ))) :=
  (readFormula_neg names φ).2

/-- The complementary pair is also available in the opposite syntactic order. -/
def readFormula_complementary_or_reverse {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) :
    Derivation (readFormula names (.or (Semiformula.neg φ) φ)) :=
  compose (negateImplication (readFormula_neg names φ).2)
    (Derivation.dne (readFormula names φ))

end EFA1.FoundationSyntax
