module
public import Champion.EFA303.Proof.FoundationFormulas

/-!
Finite support of readback, including arbitrary formulas and repeated ambient
bound labels. At bound arity zero, readback has exactly the Foundation free
variables. This is source-only, not an elaborated module.
-/

public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Semiterm Semiformula Rew)

private theorem exists_fin_zero (P : Fin 0 → Prop) : (∃ i, P i) ↔ False :=
  ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩

private theorem exists_fin_one (P : Fin 1 → Prop) :
    (∃ i, P i) ↔ P (firstIndex 0) := by
  constructor
  · rintro ⟨i, hi⟩
    have same : i = firstIndex 0 := Subsingleton.elim _ _
    simpa only [same] using hi
  · exact fun h => ⟨firstIndex 0, h⟩

private theorem exists_fin_two (P : Fin 2 → Prop) :
    (∃ i, P i) ↔ P (firstIndex 1) ∨ P secondIndex := by
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ j =>
        have same : j = firstIndex 0 := Subsingleton.elim _ _
        subst j
        exact Or.inr hi
  · rintro (h | h)
    · exact ⟨firstIndex 1, h⟩
    · exact ⟨secondIndex, h⟩

private theorem support_join {A B C P Q : Prop}
    (left : (A → C ∨ P) ∧ (P → A))
    (right : (B → C ∨ Q) ∧ (Q → B)) :
    ((A ∨ B → C ∨ (P ∨ Q)) ∧ (P ∨ Q → A ∨ B)) := by
  constructor
  · rintro (ha | hb)
    · rcases left.1 ha with hc | hp
      · exact Or.inl hc
      · exact Or.inr (Or.inl hp)
    · rcases right.1 hb with hc | hq
      · exact Or.inl hc
      · exact Or.inr (Or.inr hq)
  · rintro (hp | hq)
    · exact Or.inl (left.2 hp)
    · exact Or.inr (right.2 hq)

/-- Every readback name is ambient or genuinely free; every genuinely free name
is retained. Ambient names may repeat or coincide with free names. -/
theorem readTerm_support {n : Nat} (names : Fin n → Nat) (t : FTerm n) (z : Nat) :
    ((z ∈ termVars (readTerm names t) → (∃ i, names i = z) ∨ t.FVar? z) ∧
      (t.FVar? z → z ∈ termVars (readTerm names t))) := by
  induction t with
  | bvar i =>
      constructor
      · intro h
        have same : z = names i := List.mem_singleton.mp h
        exact Or.inl ⟨i, same.symm⟩
      · intro h
        exact False.elim (Semiterm.fvar?_bvar i z h)
  | fvar x =>
      constructor
      · intro h
        exact Or.inr ((Semiterm.fvar?_fvar x z).mpr (List.mem_singleton.mp h).symm)
      · intro h
        exact List.mem_singleton.mpr ((Semiterm.fvar?_fvar x z).mp h).symm
  | func f ts ih =>
      cases f with
      | zero =>
          simp only [readTerm, termVars, List.not_mem_nil, Semiterm.fvar?_func,
            exists_fin_zero, false_implies, and_self]
      | succ =>
          simpa only [readTerm, termVars, Semiterm.fvar?_func, exists_fin_one] using
            ih (firstIndex 0)
      | add =>
          simpa only [readTerm, termVars, List.mem_append, Semiterm.fvar?_func,
            exists_fin_two] using support_join (ih (firstIndex 1)) (ih secondIndex)
      | mul =>
          simpa only [readTerm, termVars, List.mem_append, Semiterm.fvar?_func,
            exists_fin_two] using support_join (ih (firstIndex 1)) (ih secondIndex)
      | pow =>
          simpa only [readTerm, termVars, List.mem_append, Semiterm.fvar?_func,
            exists_fin_two] using support_join (ih (firstIndex 1)) (ih secondIndex)

/-- Atom readback consumes the arbitrary-term support theorem at both positions. -/
theorem readAtom_support {n k : Nat} (names : Fin n → Nat)
    (r : RelationSymbol k) (ts : Fin k → FTerm n) (z : Nat) :
    ((z ∈ freeVars (readAtom names r ts) →
        (∃ i, names i = z) ∨ ∃ j, (ts j).FVar? z) ∧
      ((∃ j, (ts j).FVar? z) → z ∈ freeVars (readAtom names r ts))) := by
  cases r <;>
    simpa only [readAtom, freeVars, List.mem_append, exists_fin_two] using
      support_join (readTerm_support names (ts (firstIndex 1)) z)
        (readTerm_support names (ts secondIndex) z)

/-- The quantifier step removes its selected label and preserves all genuine
free names, using the proved freshness of that very label. -/
private theorem support_bind {n : Nat} (names : Fin n → Nat)
    (body : FFormula (n + 1)) (z : Nat)
    (ih :
      ((z ∈ freeVars (readFormula (binderName names body :> names) body) →
          (∃ i, (binderName names body :> names) i = z) ∨ body.FVar? z) ∧
        (body.FVar? z →
          z ∈ freeVars (readFormula (binderName names body :> names) body)))) :
    (((z ∈ freeVars (readFormula (binderName names body :> names) body) ∧
          z ≠ binderName names body) → (∃ i, names i = z) ∨ body.FVar? z) ∧
      (body.FVar? z →
        z ∈ freeVars (readFormula (binderName names body :> names) body) ∧
          z ≠ binderName names body)) := by
  constructor
  · rintro ⟨occurs, different⟩
    rcases ih.1 occurs with ⟨i, same⟩ | free
    · cases i using Fin.cases with
      | zero => exact False.elim (different same.symm)
      | succ i => exact Or.inl ⟨i, same⟩
    · exact Or.inr free
  · intro free
    refine ⟨ih.2 free, ?_⟩
    intro same
    subst z
    exact binderName_not_free names body free

/-- Finite support for every Foundation formula, without restricting formulas to
the image of encodeFormula or requiring injective ambient labels. -/
theorem readFormula_support {n : Nat} (names : Fin n → Nat) (φ : FFormula n)
    (z : Nat) :
    ((z ∈ freeVars (readFormula names φ) → (∃ i, names i = z) ∨ φ.FVar? z) ∧
      (φ.FVar? z → z ∈ freeVars (readFormula names φ))) := by
  revert names
  induction φ using Semiformula.rec' with
  | hverum =>
      intro names
      simp only [readFormula, freeVars, List.append_nil, List.not_mem_nil,
        Semiformula.fvar?_top, false_implies, and_self]
  | hfalsum =>
      intro names
      simp only [readFormula, freeVars, List.not_mem_nil,
        Semiformula.fvar?_falsum, false_implies, and_self]
  | hrel n k r ts =>
      intro names
      simpa only [readFormula, Semiformula.fvar?_rel] using
        readAtom_support names r ts z
  | hnrel n k r ts =>
      intro names
      simpa only [readFormula, EFA1.neg, freeVars, List.append_nil,
        Semiformula.fvar?_nrel] using readAtom_support names r ts z
  | hand n a b iha ihb =>
      intro names
      simpa only [readFormula, EFA1.conj, EFA1.neg, freeVars,
        List.append_nil, List.mem_append, Semiformula.fvar?_and] using
          support_join (iha names) (ihb names)
  | hor n a b iha ihb =>
      intro names
      simpa only [readFormula, EFA1.neg, freeVars, List.append_nil,
        List.mem_append, Semiformula.fvar?_or] using
          support_join (iha names) (ihb names)
  | hall n a ih =>
      intro names
      simpa only [readFormula, freeVars, List.mem_filter, bne_iff_ne,
        Semiformula.fvar?_all] using
          support_bind names a z (ih (binderName names a :> names))
  | hexs n a ih =>
      intro names
      simpa only [readFormula, EFA1.existsFormula, EFA1.neg, freeVars,
        List.append_nil, List.mem_filter, bne_iff_ne, Semiformula.fvar?_exs] using
          support_bind names a z (ih (binderName names a :> names))

/-- At the actual LK proposition arity, the free-name correspondence is exact. -/
theorem mem_freeVars_readFormula_zero_iff (φ : FFormula 0) (z : Nat) :
    z ∈ freeVars (readFormula Fin.elim0 φ) ↔ φ.FVar? z := by
  constructor
  · intro h
    rcases (readFormula_support Fin.elim0 φ z).1 h with ⟨i, _⟩ | free
    · exact Fin.elim0 i
    · exact free
  · exact (readFormula_support Fin.elim0 φ z).2

/-- The LK shift cannot introduce free name zero, even in arbitrary formulas. -/
theorem shift_formula_not_free_zero {n : Nat} (φ : FFormula n) :
    ¬ (Semiformula.shift φ).FVar? 0 := by
  intro h
  rcases Semiformula.fvar?_rew h with ⟨i, hi⟩ | ⟨z, _, hz⟩
  · simpa only [Rew.shift_bvar, Semiterm.fvar?_bvar] using hi
  · have impossible : Nat.succ z = 0 :=
      (Semiterm.fvar?_fvar (Nat.succ z) 0).mp (by
        simpa only [Rew.shift_fvar] using hz)
    exact Nat.noConfusion impossible

/-- An actual bound-arity-zero shifted LK side formula has the named eigenvariable
freshness condition needed by the literal frozen exportImp rule. -/
theorem readFormula_shift_eigenfresh (φ : FFormula 0) :
    0 ∉ freeVars (readFormula Fin.elim0 (Semiformula.shift φ)) := by
  intro occurs
  exact shift_formula_not_free_zero φ
    ((mem_freeVars_readFormula_zero_iff (Semiformula.shift φ) 0).mp occurs)

end EFA1.FoundationSyntax
