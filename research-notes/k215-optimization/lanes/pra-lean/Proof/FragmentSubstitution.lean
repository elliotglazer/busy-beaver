module

public import Champion.PRA243.Proof.DefaultExpansion

/-!
Preservation of the existential-only fragment by the pinned Foundation term
rewriting operation. This discharges the premise-fragment obligation at an
actual existential inference, including substitution below nested binders.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

namespace ExistentialOnly

/-- Term rewriting cannot introduce a universal-quantifier constructor. -/
theorem rewAux {n m : Nat} {A : Semiproposition L n}
    (h : ExistentialOnly L A) (w : Rew L Nat n Nat m) :
    ExistentialOnly L (Semiformula.rewAux w A) := by
  induction h generalizing m with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel r ts => exact .rel r (fun i => w (ts i))
  | nrel r ts => exact .nrel r (fun i => w (ts i))
  | and hA hB ihA ihB => exact .and (ihA w) (ihB w)
  | or hA hB ihA ihB => exact .or (ihA w) (ihB w)
  | exs hA ihA => exact .exs (ihA w.q)

/-- Simultaneous substitution uses the original Foundation bound-variable convention. -/
theorem subst {n m : Nat} {A : Semiproposition L n}
    (h : ExistentialOnly L A) (ts : Fin n → SyntacticSemiterm L m) :
    ExistentialOnly L (Semiformula.subst A ts) := by
  change ExistentialOnly L (Semiformula.rewAux (Rew.subst ts) A)
  exact h.rewAux (Rew.subst ts)

/-- Substituting the actual existential witness preserves the fragment. -/
theorem instantiate {A : Semiproposition L 1}
    (h : ExistentialOnly L A) (t : SyntacticTerm L) :
    ExistentialOnly L (PRA243.Herbrand.instantiate A t) :=
  h.subst (fun _ : Fin 1 => t)

/-- The exact instantiated body in an existential-rule premise lies in the fragment. -/
theorem exs_instance {A : Semiproposition L 1}
    (h : ExistentialOnly L (.exs A)) (t : SyntacticTerm L) :
    ExistentialOnly L (PRA243.Herbrand.instantiate A t) :=
  h.exs_body.instantiate t

end ExistentialOnly

/--
Pass the conclusion's fragment evidence to the complete ordered premise of
an existential inference. The witness is unrestricted and the side context
is identical on both sides.
-/
theorem existential_premise_fragment {A : Semiproposition L 1}
    {xs : List (Proposition L)} (t : SyntacticTerm L)
    (h : ∀ F ∈ (Semiformula.exs A :: xs), ExistentialOnly L F) :
    ∀ F ∈ (instantiate A t :: xs), ExistentialOnly L F := by
  intro F hF
  rcases List.mem_cons.mp hF with hprincipal | hside
  · subst F
    exact (h (.exs A) List.mem_cons_self).exs_instance t
  · exact h F (List.mem_cons_of_mem _ hside)

end PRA243.Herbrand
