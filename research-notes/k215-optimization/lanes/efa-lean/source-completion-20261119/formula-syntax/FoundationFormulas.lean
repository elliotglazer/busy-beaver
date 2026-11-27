module
public import Champion.EFA303.Proof.FoundationBoundTermSubstitution
public import Champion.EFA303.Proof.FoundationTermSubstitution
public import Foundation.FirstOrder.Syntax.Classical.Rew

/-!
Total syntax adapters for the exact frozen EFA signature.
Readback covers all Foundation formulas, including negative atoms, disjunction
and existential quantifiers. This is source-only, not an elaborated module.
-/

public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Semiterm Semiformula Rew)
open EFA1.Proof.BoundNameNormalization

abbrev FFormula (n : Nat) := Semiformula language Nat n

/-- Translate every constructor of the frozen named formula grammar. Implication
uses Foundation's actual negation-normal-form implication. -/
def encodeFormula (stack : List Nat) : Formula → FFormula stack.length
  | .falsum => .falsum
  | .eq t u => .rel .eq
      (fun i => if i.val = 0 then encodeTerm stack t else encodeTerm stack u)
  | .lt t u => .rel .lt
      (fun i => if i.val = 0 then encodeTerm stack t else encodeTerm stack u)
  | .imp a b => .or (Semiformula.neg (encodeFormula stack a)) (encodeFormula stack b)
  | .all x a => .all (encodeFormula (x :: stack) a)

/-- The exact two-argument named atom corresponding to either relation symbol. -/
def readAtom {n : Nat} (names : Fin n → Nat) :
    {k : Nat} → RelationSymbol k → (Fin k → FTerm n) → Formula
  | _, .eq, ts => .eq (readTerm names (ts (firstIndex 1))) (readTerm names (ts secondIndex))
  | _, .lt, ts => .lt (readTerm names (ts (firstIndex 1))) (readTerm names (ts secondIndex))

/-- A new binder avoids every active bound label and every actual free variable
of its body. Repeated ambient labels are allowed. -/
def binderName {n : Nat} (names : Fin n → Nat) (body : FFormula (n + 1)) : Nat :=
  freshName (Matrix.toList names ++ body.fvarList)

theorem binderName_ne {n : Nat} (names : Fin n → Nat) (body : FFormula (n + 1))
    (i : Fin n) : binderName names body ≠ names i := by
  intro same
  have absent := freshName_not_mem (Matrix.toList names ++ body.fvarList)
  apply absent
  apply List.mem_append.mpr
  exact Or.inl (Matrix.mem_toList_iff.mpr ⟨i, same.symm⟩)

theorem binderName_not_free {n : Nat} (names : Fin n → Nat)
    (body : FFormula (n + 1)) : ¬ body.FVar? (binderName names body) := by
  intro occurs
  exact freshName_not_mem (Matrix.toList names ++ body.fvarList)
    (List.mem_append.mpr (Or.inr (Semiformula.mem_fvarList_iff_fvar?.mpr occurs)))

/-- Read all eight Foundation constructors into the frozen named grammar.
Each quantifier chooses a fresh label; no encoded-image premise is used. -/
def readFormula : {n : Nat} → (Fin n → Nat) → FFormula n → Formula
  | _, _, .verum => .imp .falsum .falsum
  | _, _, .falsum => .falsum
  | _, names, .rel r ts => readAtom names r ts
  | _, names, .nrel r ts => EFA1.neg (readAtom names r ts)
  | _, names, .and a b => EFA1.conj (readFormula names a) (readFormula names b)
  | _, names, .or a b => .imp (EFA1.neg (readFormula names a)) (readFormula names b)
  | _, names, .all a =>
      let x := binderName names a
      .all x (readFormula (x :> names) a)
  | _, names, .exs a =>
      let x := binderName names a
      EFA1.existsFormula x (readFormula (x :> names) a)

/-- Every selected binding label, in syntax order. Sibling labels may repeat;
global distinctness is provided later by the proved named normalizer. -/
def readBinderNames : {n : Nat} → (Fin n → Nat) → FFormula n → List Nat
  | _, _, .verum | _, _, .falsum | _, _, .rel _ _ | _, _, .nrel _ _ => []
  | _, names, .and a b | _, names, .or a b =>
      readBinderNames names a ++ readBinderNames names b
  | _, names, .all a | _, names, .exs a =>
      let x := binderName names a
      x :: readBinderNames (x :> names) a

/-- The accounting list is the actual list of binders in the produced syntax. -/
theorem boundNames_readFormula {n : Nat} (names : Fin n → Nat) (φ : FFormula n) :
    boundNames (readFormula names φ) = readBinderNames names φ := by
  revert names
  induction φ using Semiformula.rec' with
  | hverum => intro names; rfl
  | hfalsum => intro names; rfl
  | hrel n k r ts => intro names; cases r <;> rfl
  | hnrel n k r ts => intro names; cases r <;> rfl
  | hand n a b iha ihb =>
      intro names
      simp only [readFormula, EFA1.conj, EFA1.neg, boundNames, List.append_nil,
        iha, ihb, readBinderNames]
  | hor n a b iha ihb =>
      intro names
      simp only [readFormula, EFA1.neg, boundNames, List.append_nil,
        iha, ihb, readBinderNames]
  | hall n a ih =>
      intro names
      simp only [readFormula, boundNames, ih, readBinderNames]
  | hexs n a ih =>
      intro names
      simp only [readFormula, EFA1.existsFormula, EFA1.neg, boundNames,
        List.append_nil, ih, readBinderNames]

/-- Atomic encoding has exact syntax readback, by the unchanged term roundtrip. -/
theorem read_encodeFormula_eq (stack : List Nat) (t u : Term) :
    readFormula stack.get (encodeFormula stack (.eq t u)) = .eq t u := by
  change Formula.eq (readTerm stack.get (encodeTerm stack t))
    (readTerm stack.get (encodeTerm stack u)) = Formula.eq t u
  rw [read_encodeTerm, read_encodeTerm]

theorem read_encodeFormula_lt (stack : List Nat) (t u : Term) :
    readFormula stack.get (encodeFormula stack (.lt t u)) = .lt t u := by
  change Formula.lt (readTerm stack.get (encodeTerm stack t))
    (readTerm stack.get (encodeTerm stack u)) = Formula.lt t u
  rw [read_encodeTerm, read_encodeTerm]

end EFA1.FoundationSyntax
