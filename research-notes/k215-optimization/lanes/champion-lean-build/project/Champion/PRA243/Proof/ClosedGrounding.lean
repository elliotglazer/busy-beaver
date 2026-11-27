module

public import Champion.PRA243.Proof.ExpansionSubstitution
public import Champion.PRA243.Proof.CutFreeExtraction

/-!
Ground the actual finite expansion by replacing every free variable with a
supplied closed term. The result retains all occurrences and witness branches;
every recorded witness and every argument in its finite reading is closed.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Replace each named free variable by the same represented closed term. -/
def closedSubstitution (zero : ClosedTerm L) : Nat → SyntacticTerm L :=
  fun _ => Rew.emb zero

/-- The replacement removes every free variable from an arbitrary input term. -/
theorem closedSubstitution_term (zero : ClosedTerm L) (t : SyntacticTerm L) :
    (Rew.rewrite (closedSubstitution zero) t).freeVariables = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rcases Semiterm.fvar?_rew hx with hb | hf
  · rcases hb with ⟨i, hi⟩
    exact Fin.elim0 i
  · rcases hf with ⟨z, hz, hfree⟩
    change x ∈ (Rew.rewrite (closedSubstitution zero) (Semiterm.fvar z)).freeVariables at hfree
    rw [Rew.rewrite_fvar] at hfree
    change x ∈ (Rew.emb zero : SyntacticTerm L).freeVariables at hfree
    rw [Semiterm.freeVariables_emb] at hfree
    simpa using hfree

namespace Expansion

/-- All recorded witnesses and all atom arguments in the finite reading are closed. -/
def Ground {A : Proposition L} (e : Expansion L A) : Prop :=
  match e with
  | .verum => True
  | .falsum => True
  | .rel _ ts => ∀ i, (ts i).freeVariables = ∅
  | .nrel _ ts => ∀ i, (ts i).freeVariables = ∅
  | .and left right => Ground left ∧ Ground right
  | .or left right => Ground left ∧ Ground right
  | .exsNil _ => True
  | .exsCons t head tail => t.freeVariables = ∅ ∧ Ground head ∧ Ground tail

/-- Transport of a formula index changes no witness or atom term. -/
theorem ground_cast {A B : Proposition L} (h : A = B) (e : Expansion L A) :
    Ground (cast h e) ↔ Ground e := by
  cases h
  rfl

/-- Closed substitution grounds every witness and atom in the actual typed expansion. -/
theorem substClosed_ground (zero : ClosedTerm L) {A : Proposition L} (e : Expansion L A) :
    Ground (substFree (closedSubstitution zero) e) := by
  induction e with
  | verum => exact True.intro
  | falsum => exact True.intro
  | rel r ts =>
      intro i
      exact closedSubstitution_term zero (ts i)
  | nrel r ts =>
      intro i
      exact closedSubstitution_term zero (ts i)
  | and left right ihLeft ihRight => exact ⟨ihLeft, ihRight⟩
  | or left right ihLeft ihRight => exact ⟨ihLeft, ihRight⟩
  | exsNil hA => exact True.intro
  | exsCons t head tail ihHead ihTail =>
      exact ⟨closedSubstitution_term zero t, (ground_cast _ _).mpr ihHead, ihTail⟩

end Expansion

namespace ContextExpansion

/-- Every occurrence in the finite expansion context is ground. -/
def Ground {xs : List (Proposition L)} (e : ContextExpansion L xs) : Prop :=
  match e with
  | .nil => True
  | .cons head tail => Expansion.Ground head ∧ Ground tail

/-- The whole mapped context is ground, with no occurrence discarded. -/
theorem substClosed_ground (zero : ClosedTerm L) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) : Ground (substFree (closedSubstitution zero) e) := by
  induction e with
  | nil => exact True.intro
  | cons head tail ih => exact ⟨Expansion.substClosed_ground zero head, ih⟩

end ContextExpansion

/--
The context actually extracted from the cut-free proof becomes both ground
and propositionally valid after replacing all named variables by a closed term.
-/
theorem extracted_closed_ground_valid [L.DecidableEq] (zero : ClosedTerm L)
    {Gamma : LK.Sequent L} (d : LK.Derivation Gamma)
    (hcut : d.IsCutFree) (hfrag : SequentFragment Gamma) :
    ContextExpansion.Ground
      (ContextExpansion.substFree (closedSubstitution zero) (extract d hcut hfrag).context) ∧
    (ContextExpansion.substFree (closedSubstitution zero) (extract d hcut hfrag).context).valid :=
  ⟨ContextExpansion.substClosed_ground zero (extract d hcut hfrag).context,
    ContextExpansion.substFree_valid (closedSubstitution zero)
      (extract d hcut hfrag).context (extract d hcut hfrag).valid⟩

end PRA243.Herbrand
