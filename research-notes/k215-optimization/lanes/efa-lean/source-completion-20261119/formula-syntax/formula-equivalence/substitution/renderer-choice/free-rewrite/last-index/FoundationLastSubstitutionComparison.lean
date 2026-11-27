module
public import Champion.EFA303.Proof.FoundationLastSubstitutionOperations

/-!
Full last-index substitution/readback comparison. Recursion decreases the
actual Foundation formula complexity, including below arbitrary quantifiers.
No injectivity, alpha-equivalence oracle, or substitution-success premise is
assumed. This file is source-prepared only, pending independent review and Lean.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Rew Semiterm Semiformula)
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.NamedContextCongruence

/-- Removing the source's last bound index agrees, by two finite derivations,
with actual normalized named substitution. Retained labels must differ from x;
the original formula must have no free x. The replacement is unrestricted. -/
def normalSubst_readFormula_substLast {n : Nat} (names : Fin n → Nat)
    (φ : FFormula (n + 1)) (x : Nat) (u : FTerm n) (reserve : List Nat)
    (boundFresh : ∀ i, names i ≠ x) (freeFresh : ¬ φ.FVar? x) :
    Derivation (.imp
      (normalSubstResult (readFormula (names <: x) φ) x (readTerm names u) reserve).val
      (readFormula names (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)) φ))) ×
    Derivation (.imp
      (readFormula names (Semiformula.rewAux (Rew.subst (Semiterm.bvar <: u)) φ))
      (normalSubstResult (readFormula (names <: x) φ) x (readTerm names u) reserve).val) := by
  cases φ with
  | verum =>
      simpa only [readFormula, Semiformula.rewAux, normalSubstResult_falsum_term] using
        normalSubst_imp .falsum .falsum x (readTerm names u) reserve [] []
  | falsum =>
      simp only [readFormula, Semiformula.rewAux, normalSubstResult_falsum_term]
      exact ⟨identity .falsum, identity .falsum⟩
  | rel r ts =>
      have atom := normalSubst_readAtom_substLast names x u r ts reserve boundFresh freeFresh
      simp only [readFormula, Semiformula.rewAux, atom]
      exact ⟨identity (readAtom names r (fun i => Rew.subst (Semiterm.bvar <: u) (ts i))),
        identity (readAtom names r (fun i => Rew.subst (Semiterm.bvar <: u) (ts i)))⟩
  | nrel r ts =>
      have atomFree : ¬ (Semiformula.rel r ts).FVar? x := by
        intro occurs
        exact freeFresh (Semiformula.fvar?_nrel.mpr (Semiformula.fvar?_rel.mp occurs))
      have atom := normalSubst_readAtom_substLast names x u r ts reserve boundFresh atomFree
      simp only [readFormula, Semiformula.rewAux, normalSubstResult_neg, atom]
      exact ⟨identity (EFA1.neg (readAtom names r
          (fun i => Rew.subst (Semiterm.bvar <: u) (ts i)))),
        identity (EFA1.neg (readAtom names r
          (fun i => Rew.subst (Semiterm.bvar <: u) (ts i))))⟩
  | and a b =>
      have leftFree : ¬ a.FVar? x := by
        intro occurs
        exact freeFresh ((Semiformula.fvar?_and x a b).mpr (Or.inl occurs))
      have rightFree : ¬ b.FVar? x := by
        intro occurs
        exact freeFresh ((Semiformula.fvar?_and x a b).mpr (Or.inr occurs))
      let left := normalSubst_readFormula_substLast names a x u [] boundFresh leftFree
      let right := normalSubst_readFormula_substLast names b x u [] boundFresh rightFree
      exact rendererTrans
        (normalSubst_conj (readFormula (names <: x) a) (readFormula (names <: x) b)
          x (readTerm names u) reserve [] [])
        (rendererConj left right)
  | or a b =>
      have leftFree : ¬ a.FVar? x := by
        intro occurs
        exact freeFresh ((Semiformula.fvar?_or x a b).mpr (Or.inl occurs))
      have rightFree : ¬ b.FVar? x := by
        intro occurs
        exact freeFresh ((Semiformula.fvar?_or x a b).mpr (Or.inr occurs))
      let left := normalSubst_readFormula_substLast names a x u [] boundFresh leftFree
      let right := normalSubst_readFormula_substLast names b x u [] boundFresh rightFree
      have normal := normalSubst_imp (EFA1.neg (readFormula (names <: x) a))
        (readFormula (names <: x) b) x (readTerm names u) reserve [] []
      simp only [normalSubstResult_neg] at normal
      exact rendererTrans normal (rendererImp (rendererNeg left) right)
  | all body =>
      have bodyFree : ¬ body.FVar? x := by
        intro occurs
        exact freeFresh ((Semiformula.fvar?_all x body).mpr occurs)
      let rewritten := Semiformula.rewAux
        (Rew.subst (Semiterm.bvar <: Rew.bShift u)) body
      let avoided := rewritten.fvarList ++ reserve
      let z := commonRendererLabel (names <: x) body x (readTerm names u) avoided
      have fresh := commonRendererLabel_fresh (names <: x) body x (readTerm names u) avoided
      have targetFree : ¬ rewritten.FVar? z := by
        intro occurs
        exact fresh.2.2.2.2 (List.mem_append.mpr
          (Or.inl (Semiformula.mem_fvarList_iff_fvar?.mpr occurs)))
      have targetBoundFresh : ∀ i, names i ≠ z := by
        intro i
        simpa only [Matrix.rightConcat_castSucc] using fresh.2.2.1 i.castSucc
      have liftedFresh : ∀ i, (z :> names) i ≠ x := by
        intro i
        cases i using Fin.cases with
        | zero => exact fresh.1
        | succ i => exact boundFresh i
      have bodyComparison := normalSubst_readFormula_substLast
        (z :> names) body x (Rew.bShift u) [] liftedFresh bodyFree
      simp only [← Matrix.vecCons_assoc, readTerm_bShift] at bodyComparison
      let sourceToCommon := rendererTrans
        (rendererSymm (preparedSubstitution_change_reserve
          (names <: x) (.all body) x (readTerm names u) reserve))
        (prepared_all_common (names <: x) body x (readTerm names u) avoided)
      let targetToCommon :=
        readFormula_all_with_label names rewritten z targetBoundFresh targetFree
      have result := rendererTrans sourceToCommon
        (rendererTrans (rendererAll z bodyComparison) (rendererSymm targetToCommon))
      simpa only [formula_subst_last_all] using result
  | exs body =>
      have bodyFree : ¬ body.FVar? x := by
        intro occurs
        exact freeFresh ((Semiformula.fvar?_exs x body).mpr occurs)
      let rewritten := Semiformula.rewAux
        (Rew.subst (Semiterm.bvar <: Rew.bShift u)) body
      let avoided := rewritten.fvarList ++ reserve
      let z := commonRendererLabel (names <: x) body x (readTerm names u) avoided
      have fresh := commonRendererLabel_fresh (names <: x) body x (readTerm names u) avoided
      have targetFree : ¬ rewritten.FVar? z := by
        intro occurs
        exact fresh.2.2.2.2 (List.mem_append.mpr
          (Or.inl (Semiformula.mem_fvarList_iff_fvar?.mpr occurs)))
      have targetBoundFresh : ∀ i, names i ≠ z := by
        intro i
        simpa only [Matrix.rightConcat_castSucc] using fresh.2.2.1 i.castSucc
      have liftedFresh : ∀ i, (z :> names) i ≠ x := by
        intro i
        cases i using Fin.cases with
        | zero => exact fresh.1
        | succ i => exact boundFresh i
      have bodyComparison := normalSubst_readFormula_substLast
        (z :> names) body x (Rew.bShift u) [] liftedFresh bodyFree
      simp only [← Matrix.vecCons_assoc, readTerm_bShift] at bodyComparison
      let sourceToCommon := rendererTrans
        (rendererSymm (preparedSubstitution_change_reserve
          (names <: x) (.exs body) x (readTerm names u) reserve))
        (prepared_exists_common (names <: x) body x (readTerm names u) avoided)
      let targetToCommon :=
        readFormula_exists_with_label names rewritten z targetBoundFresh targetFree
      have result := rendererTrans sourceToCommon
        (rendererTrans (rendererExists z bodyComparison) (rendererSymm targetToCommon))
      simpa only [formula_subst_last_exs] using result
termination_by φ.complexity
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
    | exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
    | exact Nat.lt_succ_self _

end EFA1.FoundationSyntax