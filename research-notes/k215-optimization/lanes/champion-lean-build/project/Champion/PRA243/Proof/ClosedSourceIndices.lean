module

public import Champion.PRA243.Proof.ClosedGrounding

/-!
Grounding preserves the exact indices of closed source formulas. The final
construction consumes the actual LK extraction and returns a ground, valid
context at its ORIGINAL occurrence list, ready for original-axiom provenance.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Any free-variable substitution fixes the exact syntax of a closed source formula. -/
theorem closed_formula_fixed (sigma : Nat → SyntacticTerm L)
    (A : Proposition L) (hclosed : A.freeVariables = ∅) :
    Semiformula.rewAux (Rew.rewrite sigma) A = A := by
  have hb : ∀ i : Fin 0, Rew.rewrite sigma (Semiterm.bvar i) = Semiterm.bvar i :=
    fun i => Fin.elim0 i
  have hf : ∀ x, A.FVar? x →
      Rew.rewrite sigma (Semiterm.fvar x) = Semiterm.fvar x := by
    intro x hx
    change x ∈ A.freeVariables at hx
    rw [hclosed] at hx
    exact False.elim (by simpa using hx)
  have h := Semiformula.rew_eq_self_of (ω := Rew.rewrite sigma) (φ := A) hb hf
  have app_eq (B : Proposition L) :
      Rewriting.app (Rew.rewrite sigma) B = Semiformula.rewAux (Rew.rewrite sigma) B := by
    rfl
  simpa only [app_eq] using h

namespace Expansion

/-- Ground a closed-source expansion, then return to its identical original formula index. -/
def groundClosed (zero : ClosedTerm L) {A : Proposition L} (e : Expansion L A)
    (hclosed : A.freeVariables = ∅) : Expansion L A :=
  cast (closed_formula_fixed (closedSubstitution zero) A hclosed)
    (substFree (closedSubstitution zero) e)

/-- Returning to the original closed index retains every grounded witness and atom. -/
theorem groundClosed_ground (zero : ClosedTerm L) {A : Proposition L} (e : Expansion L A)
    (hclosed : A.freeVariables = ∅) : Ground (groundClosed zero e hclosed) :=
  (ground_cast _ _).mpr (substClosed_ground zero e)

/-- Original-index transport preserves the exact pulled-back valuation semantics. -/
theorem groundClosed_holds (zero : ClosedTerm L) {A : Proposition L} (e : Expansion L A)
    (hclosed : A.freeVariables = ∅) (v : AtomValuation L) :
    (groundClosed zero e hclosed).holds v ↔
      e.holds (AtomValuation.pullback (Rew.rewrite (closedSubstitution zero)) v) := by
  change (cast _ (substFree (closedSubstitution zero) e)).reading.holds v ↔ _
  rw [cast_reading]
  exact substFree_holds (closedSubstitution zero) e v

end Expansion

namespace ContextExpansion

/-- Ground every closed source occurrence while preserving the exact original list index. -/
def groundClosed (zero : ClosedTerm L) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) :
    (∀ A ∈ xs, A.freeVariables = ∅) → ContextExpansion L xs :=
  match e with
  | .nil => fun _ => .nil
  | .cons head tail => fun h =>
      .cons (Expansion.groundClosed zero head (h _ List.mem_cons_self))
        (groundClosed zero tail (fun A hA => h A (List.mem_cons_of_mem _ hA)))
termination_by structural e

/-- Every original occurrence contains only closed witnesses and atom arguments. -/
theorem groundClosed_ground (zero : ClosedTerm L) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) (h : ∀ A ∈ xs, A.freeVariables = ∅) :
    Ground (groundClosed zero e h) := by
  induction e with
  | nil => exact True.intro
  | cons head tail ih =>
      exact ⟨Expansion.groundClosed_ground zero head (h _ List.mem_cons_self),
        ih (fun A hA => h A (List.mem_cons_of_mem _ hA))⟩

/-- Grounding at original indices uses one common atom-valuation pullback. -/
theorem groundClosed_holds (zero : ClosedTerm L) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) (h : ∀ A ∈ xs, A.freeVariables = ∅)
    (v : AtomValuation L) :
    (groundClosed zero e h).holds v ↔
      e.holds (AtomValuation.pullback (Rew.rewrite (closedSubstitution zero)) v) := by
  induction e with
  | nil => rfl
  | cons head tail ih =>
      exact or_congr (Expansion.groundClosed_holds zero head (h _ List.mem_cons_self) v)
        (ih (fun A hA => h A (List.mem_cons_of_mem _ hA)))

/-- Validity is retained at the same original source-formula list. -/
theorem groundClosed_valid (zero : ClosedTerm L) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) (h : ∀ A ∈ xs, A.freeVariables = ∅)
    (he : e.valid) : (groundClosed zero e h).valid := by
  intro v
  exact (groundClosed_holds zero e h v).mpr
    (he (AtomValuation.pullback (Rew.rewrite (closedSubstitution zero)) v))

end ContextExpansion

/--
Ground the actual extracted proof context at its exact original occurrence list.
Closedness is a syntactic property of the supplied source sequent, discharged
by the eventual closed universal-axiom roots; no extraction result is assumed.
-/
def groundExtractedOriginal [L.DecidableEq] (zero : ClosedTerm L)
    {Gamma : LK.Sequent L} (d : LK.Derivation Gamma)
    (hcut : d.IsCutFree) (hfrag : SequentFragment Gamma)
    (hclosed : ∀ A ∈ Gamma, A.freeVariables = ∅) :
    {e : ContextExpansion L (extract d hcut hfrag).traversal.toList //
      e.Ground ∧ e.valid} := by
  let original := extract d hcut hfrag
  have hlist : ∀ A ∈ original.traversal.toList, A.freeVariables = ∅ := by
    intro A hA
    have hm : A ∈ (original.traversal.toList : Multiset (Proposition L)) :=
      Multiset.mem_coe.mpr hA
    rw [original.traversal.coe_toList] at hm
    exact hclosed A hm
  exact ⟨ContextExpansion.groundClosed zero original.context hlist,
    ContextExpansion.groundClosed_ground zero original.context hlist,
    ContextExpansion.groundClosed_valid zero original.context hlist original.valid⟩

end PRA243.Herbrand
