module
public import Champion.EFA303.Proof.FoundationTerms
public import Foundation.Syntax.Predicate.Rew

/-!
Term substitution across the exact frozen EFA1 and Foundation syntax.
This is a source-only helper awaiting independent review and compilation.
The bound-name freshness conditions concern syntax, not arithmetic or consistency.
-/

public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Rew Semiterm)

/-- Reading an arbitrary Foundation term commutes with free-variable substitution,
provided the substituted name is not one of the names assigned to bound indices. -/
theorem readTerm_rewrite_subst {n : Nat} (names : Fin n → Nat) (x : Nat)
    (u t : FTerm n) (fresh : ∀ i : Fin n, names i ≠ x) :
    readTerm names
        (Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y) t) =
      substTerm (readTerm names t) x (readTerm names u) := by
  induction t with
  | bvar i =>
      change Term.var (names i) =
        if names i = x then readTerm names u else Term.var (names i)
      exact (if_neg (fresh i)).symm
  | fvar y =>
      change readTerm names (if y = x then u else Semiterm.fvar y) =
        if y = x then readTerm names u else Term.var y
      by_cases same : y = x
      · simp only [same, ite_true]
      · simp only [same, ite_false, readTerm]
  | func f ts ih =>
      cases f with
      | zero => rfl
      | succ => exact congrArg Term.succ (ih (firstIndex 0))
      | add => exact congrArg₂ Term.add (ih (firstIndex 1)) (ih secondIndex)
      | mul => exact congrArg₂ Term.mul (ih (firstIndex 1)) (ih secondIndex)
      | pow => exact congrArg₂ Term.pow (ih (firstIndex 1)) (ih secondIndex)

/-- With no bound indices the arbitrary-term readback has no freshness premise. -/
theorem readTerm_rewrite_subst_empty (x : Nat) (u t : FTerm 0) :
    readTerm Fin.elim0
        (Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y) t) =
      substTerm (readTerm Fin.elim0 t) x (readTerm Fin.elim0 u) :=
  readTerm_rewrite_subst Fin.elim0 x u t (fun i => Fin.elim0 i)

/-- Encoding a substitution for a name free of the binder stack is exactly
Foundation free-variable rewriting. The stack may contain repeated names. -/
theorem rewrite_encodeTerm_subst (stack : List Nat) (x : Nat) (u t : Term)
    (fresh : x ∉ stack) :
    Rew.rewrite
        (fun y => if y = x then encodeTerm stack u else Semiterm.fvar y)
        (encodeTerm stack t) =
      encodeTerm stack (substTerm t x u) := by
  induction t with
  | zero =>
      simp only [encodeTerm, substTerm, Rew.func']
      apply congrArg (fun args : Fin 0 → FTerm stack.length =>
        (Semiterm.func FunctionSymbol.zero args : FTerm stack.length))
      funext i
      exact Fin.elim0 i
  | var y =>
      by_cases same : y = x
      · subst y
        have miss : lookupName stack x = none :=
          (lookupName_none_iff stack x).mpr fresh
        simp only [encodeTerm, substTerm, variableTerm, miss,
          Rew.rewrite_fvar, if_pos rfl]
      · simp only [substTerm, same, ite_false, encodeTerm]
        cases found : lookupName stack y with
        | none =>
            simp only [variableTerm, found, Rew.rewrite_fvar, same, ite_false]
        | some i =>
            simp only [variableTerm, found, Rew.rewrite_bvar]
  | succ a ih =>
      exact congrArg (fun v : FTerm stack.length =>
        (Semiterm.func FunctionSymbol.succ (fun _ => v) : FTerm stack.length)) ih
  | add a b iha ihb =>
      simp only [encodeTerm, substTerm, Rew.func']
      apply congrArg (fun args : Fin 2 → FTerm stack.length =>
        (Semiterm.func FunctionSymbol.add args : FTerm stack.length))
      funext i
      by_cases first : i.val = 0
      · simpa only [first, ite_true] using iha
      · simpa only [first, ite_false] using ihb
  | mul a b iha ihb =>
      simp only [encodeTerm, substTerm, Rew.func']
      apply congrArg (fun args : Fin 2 → FTerm stack.length =>
        (Semiterm.func FunctionSymbol.mul args : FTerm stack.length))
      funext i
      by_cases first : i.val = 0
      · simpa only [first, ite_true] using iha
      · simpa only [first, ite_false] using ihb
  | pow a b iha ihb =>
      simp only [encodeTerm, substTerm, Rew.func']
      apply congrArg (fun args : Fin 2 → FTerm stack.length =>
        (Semiterm.func FunctionSymbol.pow args : FTerm stack.length))
      funext i
      by_cases first : i.val = 0
      · simpa only [first, ite_true] using iha
      · simpa only [first, ite_false] using ihb

/-- The encoded replacement reads back to the literal frozen substitution result. -/
theorem readTerm_rewrite_encodeTerm (stack : List Nat) (x : Nat) (u t : Term)
    (fresh : x ∉ stack) :
    readTerm stack.get
        (Rew.rewrite
          (fun y => if y = x then encodeTerm stack u else Semiterm.fvar y)
          (encodeTerm stack t)) =
      substTerm t x u := by
  rw [rewrite_encodeTerm_subst stack x u t fresh, read_encodeTerm]

end EFA1.FoundationSyntax