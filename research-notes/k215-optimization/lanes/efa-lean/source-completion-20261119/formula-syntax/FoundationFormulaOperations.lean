module
public import Champion.EFA303.Proof.FoundationFormulaSupport

/-!
Actual Foundation q/free/shift consumers. Atom substitution is proved from the
unchanged arbitrary-term lemmas. Formula equations expose the genuine lifted
operation; they do not assert a named capture-avoiding commutation theorem.
-/

public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Semiterm Semiformula Rew)

/-- Free-name atom substitution consumes the original term-substitution helper.
The freshness premise only prevents a bound label from being substituted. -/
theorem readAtom_rewrite_subst {n k : Nat} (names : Fin n → Nat) (x : Nat)
    (u : FTerm n) (r : RelationSymbol k) (ts : Fin k → FTerm n)
    (fresh : ∀ i : Fin n, names i ≠ x) :
    subst? (readAtom names r ts) x (readTerm names u) =
      some (readAtom names r
        (fun i => Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y) (ts i))) := by
  have step : ∀ i,
      readTerm names (Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y) (ts i)) =
        substTerm (readTerm names (ts i)) x (readTerm names u) :=
    fun i => readTerm_rewrite_subst names x u (ts i) fresh
  cases r <;> simp only [readAtom, subst?, step]

/-- Atoms consume last-index term substitution at each actual argument.
The input atom and all argument terms are arbitrary. -/
theorem readAtom_subst_last {n k : Nat} (names : Fin n → Nat) (x : Nat)
    (u : FTerm n) (r : RelationSymbol k) (ts : Fin k → FTerm (n + 1))
    (boundFresh : ∀ i : Fin n, names i ≠ x)
    (freeFresh : ¬ (Semiformula.rel r ts).FVar? x) :
    subst? (readAtom (names <: x) r ts) x (readTerm names u) =
      some (readAtom names r (fun i => Rew.subst (Semiterm.bvar <: u) (ts i))) := by
  have childFresh : ∀ i, ¬ (ts i).FVar? x := by
    intro i h
    exact freeFresh (Semiformula.fvar?_rel.mpr ⟨i, h⟩)
  have step : ∀ i, readTerm names (Rew.subst (Semiterm.bvar <: u) (ts i)) =
      substTerm (readTerm (names <: x) (ts i)) x (readTerm names u) :=
    fun i => readTerm_subst_last names x u (ts i) boundFresh (childFresh i)
  cases r <;> simp only [readAtom, subst?, step]

/-- The one-step lifted atom law uses the actual q operation and the unchanged
term q law. The replacement remains unrestricted at term/atom scope. -/
theorem readAtom_q_subst_last {n k : Nat} (names : Fin n → Nat)
    (x label : Nat) (u : FTerm n) (r : RelationSymbol k)
    (ts : Fin k → FTerm (n + 1 + 1))
    (boundFresh : ∀ i : Fin n, names i ≠ x) (labelFresh : label ≠ x)
    (freeFresh : ¬ (Semiformula.rel r ts).FVar? x) :
    subst? (readAtom ((label :> names) <: x) r ts) x (readTerm names u) =
      some (readAtom (label :> names) r
        (fun i => (Rew.subst (Semiterm.bvar <: u)).q (ts i))) := by
  have childFresh : ∀ i, ¬ (ts i).FVar? x := by
    intro i h
    exact freeFresh (Semiformula.fvar?_rel.mpr ⟨i, h⟩)
  have step : ∀ i,
      readTerm (label :> names) ((Rew.subst (Semiterm.bvar <: u)).q (ts i)) =
        substTerm (readTerm ((label :> names) <: x) (ts i)) x (readTerm names u) :=
    fun i => readTerm_q_subst_last names x label u (ts i)
      boundFresh labelFresh (childFresh i)
  cases r <;> simp only [readAtom, subst?, step]

/-- Opening the last variable as zero and shifting the old free variables is
the literal Foundation free operation, consumed at each atom argument. -/
theorem readAtom_free {n k : Nat} (names : Fin n → Nat)
    (r : RelationSymbol k) (ts : Fin k → FTerm (n + 1)) :
    readAtom names r (fun i => Rew.free (ts i)) =
      readAtom (names <: 0) r (fun i => Rew.shift (ts i)) := by
  cases r <;> simp only [readAtom, readTerm_free]

/-- Actual substitution below a universal quantifier retains its new index
and bound-shifts the replacement. This covers an arbitrary body. -/
theorem formula_subst_last_all {n : Nat} (u : FTerm n) (body : FFormula (n + 1 + 1)) :
    Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)) (.all body) =
      .all (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: Rew.bShift u)) body) := by
  change Semiformula.all
      (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)).q body) = _
  rw [q_subst_last]

theorem formula_subst_last_exs {n : Nat} (u : FTerm n) (body : FFormula (n + 1 + 1)) :
    Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)) (.exs body) =
      .exs (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: Rew.bShift u)) body) := by
  change Semiformula.exs
      (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)).q body) = _
  rw [q_subst_last]

/-- The transformed body selects its own binder. Equating this binder with the
original choice would require a separate alpha proof, not a definitional rewrite. -/
theorem readFormula_rew_all {n m : Nat} (names : Fin m → Nat)
    (ω : Rew language Nat n Nat m) (body : FFormula (n + 1)) :
    readFormula names (Semiformula.rewAux ω (.all body)) =
      .all (binderName names (Semiformula.rewAux ω.q body))
        (readFormula (binderName names (Semiformula.rewAux ω.q body) :> names)
          (Semiformula.rewAux ω.q body)) := rfl

theorem readFormula_rew_exs {n m : Nat} (names : Fin m → Nat)
    (ω : Rew language Nat n Nat m) (body : FFormula (n + 1)) :
    readFormula names (Semiformula.rewAux ω (.exs body)) =
      EFA1.existsFormula (binderName names (Semiformula.rewAux ω.q body))
        (readFormula (binderName names (Semiformula.rewAux ω.q body) :> names)
          (Semiformula.rewAux ω.q body)) := rfl

theorem formula_free_all {n : Nat} (body : FFormula (n + 1 + 1)) :
    Semiformula.free (.all body) = .all (Semiformula.free body) := by
  change Semiformula.all (Semiformula.rewAux (Rew.free (L := language) (n := n)).q body) =
    Semiformula.all (Semiformula.rewAux Rew.free body)
  rw [Rew.q_free]

theorem formula_free_exs {n : Nat} (body : FFormula (n + 1 + 1)) :
    Semiformula.free (.exs body) = .exs (Semiformula.free body) := by
  change Semiformula.exs (Semiformula.rewAux (Rew.free (L := language) (n := n)).q body) =
    Semiformula.exs (Semiformula.rewAux Rew.free body)
  rw [Rew.q_free]

theorem formula_shift_all {n : Nat} (body : FFormula (n + 1)) :
    Semiformula.shift (.all body) = .all (Semiformula.shift body) := by
  change Semiformula.all (Semiformula.rewAux (Rew.shift (L := language) (n := n)).q body) =
    Semiformula.all (Semiformula.rewAux Rew.shift body)
  rw [Rew.q_shift]

theorem formula_shift_exs {n : Nat} (body : FFormula (n + 1)) :
    Semiformula.shift (.exs body) = .exs (Semiformula.shift body) := by
  change Semiformula.exs (Semiformula.rewAux (Rew.shift (L := language) (n := n)).q body) =
    Semiformula.exs (Semiformula.rewAux Rew.shift body)
  rw [Rew.q_shift]

/-- The exact frozen rule consumes the proved shifted-side eigenvariable condition. -/
def exportShiftedReadback (φ : FFormula 0) (b : Formula) :
    Derivation (.imp (.all 0 (.imp (readFormula Fin.elim0 (Semiformula.shift φ)) b))
      (.imp (readFormula Fin.elim0 (Semiformula.shift φ)) (.all 0 b))) :=
  Derivation.exportImp 0 (readFormula Fin.elim0 (Semiformula.shift φ)) b
    (readFormula_shift_eigenfresh φ)

end EFA1.FoundationSyntax
