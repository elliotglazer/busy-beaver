module
public import Champion.EFA303.Proof.FaithfulRendererChoice

/-!
The exact free-name rewriting map, its actual quantifier lift, and the atomic
comparison for arbitrary replacement terms. The renderer-choice import is a
source dependency, not evidence of Lean verification.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Rew Semiterm Semiformula)
open EFA1.Proof.BoundNameNormalization

/-- The literal Foundation rewrite used by the requested comparison. -/
def freeRewrite {n : Nat} (x : Nat) (u : FTerm n) : Rew language Nat n Nat n :=
  Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y)

/-- The actual q operation fixes the new inner index and bound-shifts the
replacement; no equation about formula readback is assumed. -/
theorem q_freeRewrite {n : Nat} (x : Nat) (u : FTerm n) :
    (freeRewrite x u).q = freeRewrite x (Rew.bShift u) := by
  simp only [freeRewrite, Rew.q_rewrite]
  apply congrArg Rew.rewrite
  funext y
  change Rew.bShift (if y = x then u else Semiterm.fvar y) =
    if y = x then Rew.bShift u else Semiterm.fvar y
  by_cases same : y = x
  · simp only [if_pos same]
  · simp only [if_neg same, Rew.bShift_fvar]

theorem formula_freeRewrite_all {n : Nat} (x : Nat) (u : FTerm n)
    (body : FFormula (n + 1)) :
    Semiformula.rewAux (freeRewrite x u) (.all body) =
      .all (Semiformula.rewAux (freeRewrite x (Rew.bShift u)) body) := by
  change Semiformula.all (Semiformula.rewAux (freeRewrite x u).q body) = _
  rw [q_freeRewrite]

theorem formula_freeRewrite_exists {n : Nat} (x : Nat) (u : FTerm n)
    (body : FFormula (n + 1)) :
    Semiformula.rewAux (freeRewrite x u) (.exs body) =
      .exs (Semiformula.rewAux (freeRewrite x (Rew.bShift u)) body) := by
  change Semiformula.exs (Semiformula.rewAux (freeRewrite x u).q body) = _
  rw [q_freeRewrite]

/-- The actual computed output on falsum is falsum for every replacement. -/
theorem normalSubstResult_falsum_term (x : Nat) (u : Term) (reserve : List Nat) :
    (normalSubstResult .falsum x u reserve).val = .falsum :=
  Option.some.inj ((normalSubstResult .falsum x u reserve).property.symm.trans rfl)

/-- Atom readback consumes the unchanged arbitrary-term free substitution law
and identifies the actual normalized partial-substitution output. -/
theorem normalSubst_readAtom_freeRewrite {n k : Nat} (names : Fin n → Nat)
    (x : Nat) (u : FTerm n) (r : RelationSymbol k) (ts : Fin k → FTerm n)
    (reserve : List Nat) (boundFresh : ∀ i, names i ≠ x) :
    (normalSubstResult (readAtom names r ts) x (readTerm names u) reserve).val =
      readAtom names r (fun i => freeRewrite x u (ts i)) := by
  have normal :
      (normalize (readAtom names r ts)
        (normalSubstForbidden x (readTerm names u) reserve)).result =
          readAtom names r ts := by
    cases r <;> rfl
  apply Option.some.inj
  apply (normalSubstResult (readAtom names r ts) x (readTerm names u) reserve).property.symm.trans
  rw [normal]
  exact readAtom_rewrite_subst names x u r ts boundFresh

end EFA1.FoundationSyntax