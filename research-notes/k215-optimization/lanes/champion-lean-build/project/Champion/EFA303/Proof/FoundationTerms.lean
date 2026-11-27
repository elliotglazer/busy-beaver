module
public import Champion.EFA303.Proof.NormalizationFreeVars
public import Foundation.Syntax.Predicate.Term
import Init.Data.Option.Lemmas

/-!
The exact EFA signature and the named/de Bruijn term interface.
The nearest matching binder is selected, so repeated stack names preserve shadowing.
Reading a translated term returns the literal frozen EFA1 term, for every stack.
-/

@[expose] public section
namespace EFA1.FoundationSyntax

/-- Exactly the function symbols of the frozen EFA1 term grammar. -/
inductive FunctionSymbol : Nat → Type where
  | zero : FunctionSymbol 0
  | succ : FunctionSymbol 1
  | add : FunctionSymbol 2
  | mul : FunctionSymbol 2
  | pow : FunctionSymbol 2

/-- Exactly equality and strict order, each with two arguments. -/
inductive RelationSymbol : Nat → Type where
  | eq : RelationSymbol 2
  | lt : RelationSymbol 2

/-- The fixed signature used by the Foundation adapter. -/
def language : FFL.FirstOrder.Language where
  Func := FunctionSymbol
  Rel := RelationSymbol

abbrev FTerm (n : Nat) := FFL.FirstOrder.Semiterm language Nat n

def firstIndex (n : Nat) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
def secondIndex : Fin 2 := ⟨1, by decide⟩

/-- Find the nearest matching binding name, starting with de Bruijn index zero. -/
def lookupName : (stack : List Nat) → Nat → Option (Fin stack.length)
  | [], _ => none
  | i :: is, x =>
      if x = i then some (firstIndex is.length)
      else (lookupName is x).map Fin.succ

/-- A matching innermost binder always takes precedence. -/
theorem lookupName_head (x : Nat) (stack : List Nat) :
    lookupName (x :: stack) x = some (firstIndex stack.length) :=
  ite_eq_left rfl

/-- Failure of binder lookup is exactly absence from the binder-name stack. -/
theorem lookupName_none_iff (stack : List Nat) (x : Nat) :
    lookupName stack x = none ↔ x ∉ stack := by
  induction stack with
  | nil =>
      constructor
      · intro _
        exact List.not_mem_nil
      · intro _
        rfl
  | cons i is ih =>
      by_cases hx : x = i
      · subst i
        constructor
        · intro h
          rw [lookupName_head] at h
          cases h
        · intro h
          exact False.elim (h List.mem_cons_self)
      · have step : lookupName (i :: is) x = (lookupName is x).map Fin.succ :=
          ite_eq_right hx
        rw [step, Option.map_eq_none_iff, ih]
        constructor
        · exact List.not_mem_cons_of_ne_of_not_mem hx
        · exact List.not_mem_of_not_mem_cons

/-- A successful index reads back to the name that was looked up. -/
theorem get_lookupName (stack : List Nat) (x : Nat) (i : Fin stack.length)
    (success : lookupName stack x = some i) : stack.get i = x := by
  induction stack generalizing i with
  | nil => exact Fin.elim0 i
  | cons head tail ih =>
      by_cases hx : x = head
      · have same : firstIndex tail.length = i := Option.some.inj (by
          simpa only [lookupName, hx, ite_true] using success)
        subst i
        exact hx.symm
      · simp only [lookupName, hx, ite_false] at success
        cases ht : lookupName tail x with
        | none =>
            rw [ht] at success
            cases success
        | some j =>
            rw [ht] at success
            have same : j.succ = i := Option.some.inj success
            subst i
            exact ih j ht

/-- Bound names become de Bruijn indices; other names remain literal free variables. -/
def variableTerm (stack : List Nat) (x : Nat) : FTerm stack.length :=
  match lookupName stack x with
  | some i => .bvar i
  | none => .fvar x

/-- Read a Foundation term using explicit names for its bound-variable indices. -/
def readTerm {n : Nat} (names : Fin n → Nat) : FTerm n → Term
  | .bvar i => .var (names i)
  | .fvar x => .var x
  | .func .zero _ => .zero
  | .func .succ ts => .succ (readTerm names (ts (firstIndex 0)))
  | .func .add ts => .add (readTerm names (ts (firstIndex 1)))
      (readTerm names (ts secondIndex))
  | .func .mul ts => .mul (readTerm names (ts (firstIndex 1)))
      (readTerm names (ts secondIndex))
  | .func .pow ts => .pow (readTerm names (ts (firstIndex 1)))
      (readTerm names (ts secondIndex))

/-- Translate each frozen term constructor without changing its arity or operation. -/
def encodeTerm (stack : List Nat) : Term → FTerm stack.length
  | .zero => .func .zero (fun i => Fin.elim0 i)
  | .var x => variableTerm stack x
  | .succ a => .func .succ (fun _ => encodeTerm stack a)
  | .add a b => .func .add (fun i => if i.val = 0 then encodeTerm stack a else encodeTerm stack b)
  | .mul a b => .func .mul (fun i => if i.val = 0 then encodeTerm stack a else encodeTerm stack b)
  | .pow a b => .func .pow (fun i => if i.val = 0 then encodeTerm stack a else encodeTerm stack b)

/-- Variable translation reads back correctly even when a stack repeats a name. -/
theorem read_variableTerm (stack : List Nat) (x : Nat) :
    readTerm stack.get (variableTerm stack x) = .var x := by
  cases h : lookupName stack x with
  | none => simp only [variableTerm, h, readTerm]
  | some i => simp only [variableTerm, h, readTerm, get_lookupName stack x i h]

/-- The actual named/de Bruijn encoding has an exact term readback on every stack. -/
theorem read_encodeTerm (stack : List Nat) (t : Term) :
    readTerm stack.get (encodeTerm stack t) = t := by
  induction t with
  | zero => rfl
  | var x => exact read_variableTerm stack x
  | succ a ih => exact congrArg Term.succ ih
  | add a b iha ihb =>
      change Term.add (readTerm stack.get (encodeTerm stack a))
        (readTerm stack.get (encodeTerm stack b)) = Term.add a b
      rw [iha, ihb]
  | mul a b iha ihb =>
      change Term.mul (readTerm stack.get (encodeTerm stack a))
        (readTerm stack.get (encodeTerm stack b)) = Term.mul a b
      rw [iha, ihb]
  | pow a b iha ihb =>
      change Term.pow (readTerm stack.get (encodeTerm stack a))
        (readTerm stack.get (encodeTerm stack b)) = Term.pow a b
      rw [iha, ihb]

end EFA1.FoundationSyntax
