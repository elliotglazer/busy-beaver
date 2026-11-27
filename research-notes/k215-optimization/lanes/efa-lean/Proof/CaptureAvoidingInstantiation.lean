module
public import Champion.EFA303.Proof.BoundNameNormalization

/-!
Arbitrary-term substitution into a theorem after proved bound-name normalization.
Source: review/efa1-alpha-substitution-source.txt, sections 4 and 5.
No capture-admissibility assumption is left on the final proof-producing operation.
-/

@[expose] public section
namespace EFA1.Proof.CaptureAvoidingInstantiation
open EFA1.Syntax
open BoundNameNormalization

/-- Avoiding every variable of the replacement term makes partial substitution succeed. -/
theorem exists_subst_of_bound_fresh (a : Formula) (x : Nat) (u : Term)
    (fresh : ∀ i : Nat, i ∈ boundNames a → i ∉ termVars u) :
    ∃ b : Formula, subst? a x u = some b := by
  induction a with
  | falsum => exact ⟨.falsum, rfl⟩
  | eq t v => exact ⟨.eq (substTerm t x u) (substTerm v x u), rfl⟩
  | lt t v => exact ⟨.lt (substTerm t x u) (substTerm v x u), rfl⟩
  | imp a b iha ihb =>
      have fa : ∀ i : Nat, i ∈ boundNames a → i ∉ termVars u :=
        fun i hi => fresh i (List.mem_append.mpr (Or.inl hi))
      have fb : ∀ i : Nat, i ∈ boundNames b → i ∉ termVars u :=
        fun i hi => fresh i (List.mem_append.mpr (Or.inr hi))
      obtain ⟨a', ha⟩ := iha fa
      obtain ⟨b', hb⟩ := ihb fb
      refine ⟨.imp a' b', ?_⟩
      simp only [subst?, ha, hb]
      rfl
  | all i a ih =>
      have capture : hasNat i (termVars u) = false :=
        hasNat_false_of_not_mem i (termVars u) (fresh i List.mem_cons_self)
      by_cases short : (i == x || !(hasNat x (freeVars a))) = true
      · refine ⟨.all i a, ?_⟩
        simp only [subst?, short, ite_true]
      · have fa : ∀ j : Nat, j ∈ boundNames a → j ∉ termVars u :=
          fun j hj => fresh j (List.mem_cons.mpr (Or.inr hj))
        obtain ⟨a', ha⟩ := ih fa
        refine ⟨.all i a', ?_⟩
        simp only [subst?, short, capture, Bool.false_eq_true, ite_false, ha]
        rfl

/-- Inspect the partial function to obtain its actual successful syntax result. -/
def substResultOfBoundFresh (a : Formula) (x : Nat) (u : Term)
    (fresh : ∀ i : Nat, i ∈ boundNames a → i ∉ termVars u) :
    {b : Formula // subst? a x u = some b} :=
  match success : subst? a x u with
  | some b => ⟨b, rfl⟩
  | none => False.elim (by
      obtain ⟨b, hb⟩ := exists_subst_of_bound_fresh a x u fresh
      rw [success] at hb
      cases hb)

/-- A concrete instance of the fixed normalized formula, together with its finite proof. -/
structure TheoremInstance (a : Formula) (x : Nat) (u : Term) where
  result : Formula
  substitution : subst? (normalize a (termVars u)).result x u = some result
  derivation : Derivation result

/-- Normalize binders, then apply the literal GEN/instantiate/MP proof construction. -/
def instantiateTheorem {a : Formula} (p : Derivation a) (x : Nat) (u : Term) :
    TheoremInstance a x u :=
  let normal := normalize a (termVars u)
  let instanceResult := substResultOfBoundFresh normal.result x u normal.fresh
  let normalizedProof : Derivation normal.result := Derivation.mp p normal.forward
  let quantified : Derivation (.all x normal.result) :=
    Derivation.generalize x normalizedProof
  let specialized : Derivation (.imp (.all x normal.result) instanceResult.val) :=
    Derivation.instantiate x normal.result instanceResult.val u instanceResult.property
  { result := instanceResult.val
    substitution := instanceResult.property
    derivation := Derivation.mp quantified specialized }

end EFA1.Proof.CaptureAvoidingInstantiation
