module
public import Champion.EFA303.Proof.FoundationFreeRewriteOperations

/-!
The full free-variable substitution/readback comparison, by structural induction
on every Foundation formula. Each quantifier uses an actually computed common
label fresh for both bodies, actual q lifting, and the smaller-body comparison.
This source has not been elaborated.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Rew Semiterm Semiformula)
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.NamedContextCongruence

/-- Arbitrary Foundation free substitution agrees up to two finite frozen
derivations with the actual normalized named substitution result. The only
source condition prevents substitution from changing retained ambient labels. -/
def normalSubst_readFormula_freeRewrite {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : FTerm n) (reserve : List Nat)
    (boundFresh : ∀ i, names i ≠ x) :
    Derivation (.imp
      (normalSubstResult (readFormula names φ) x (readTerm names u) reserve).val
      (readFormula names (Semiformula.rewAux (freeRewrite x u) φ))) ×
    Derivation (.imp (readFormula names (Semiformula.rewAux (freeRewrite x u) φ))
      (normalSubstResult (readFormula names φ) x (readTerm names u) reserve).val) := by
  revert boundFresh
  revert names x u reserve
  induction φ using Semiformula.rec' with
  | hverum =>
      intro names x u reserve boundFresh
      simpa only [readFormula, Semiformula.rewAux, normalSubstResult_falsum_term] using
        normalSubst_imp .falsum .falsum x (readTerm names u) reserve [] []
  | hfalsum =>
      intro names x u reserve boundFresh
      simp only [readFormula, Semiformula.rewAux, normalSubstResult_falsum_term]
      exact ⟨identity .falsum, identity .falsum⟩
  | hrel n k r ts =>
      intro names x u reserve boundFresh
      have atom := normalSubst_readAtom_freeRewrite names x u r ts reserve boundFresh
      simp only [readFormula, Semiformula.rewAux, atom]
      exact ⟨identity (readAtom names r (fun i => freeRewrite x u (ts i))),
        identity (readAtom names r (fun i => freeRewrite x u (ts i)))⟩
  | hnrel n k r ts =>
      intro names x u reserve boundFresh
      have atom := normalSubst_readAtom_freeRewrite names x u r ts reserve boundFresh
      simp only [readFormula, Semiformula.rewAux, normalSubstResult_neg, atom]
      exact ⟨identity (EFA1.neg (readAtom names r (fun i => freeRewrite x u (ts i)))),
        identity (EFA1.neg (readAtom names r (fun i => freeRewrite x u (ts i))))⟩
  | hand n a b iha ihb =>
      intro names x u reserve boundFresh
      let left := iha names x u [] boundFresh
      let right := ihb names x u [] boundFresh
      exact rendererTrans
        (normalSubst_conj (readFormula names a) (readFormula names b)
          x (readTerm names u) reserve [] [])
        (rendererConj left right)
  | hor n a b iha ihb =>
      intro names x u reserve boundFresh
      let left := iha names x u [] boundFresh
      let right := ihb names x u [] boundFresh
      have normal := normalSubst_imp (EFA1.neg (readFormula names a))
        (readFormula names b) x (readTerm names u) reserve [] []
      simp only [normalSubstResult_neg] at normal
      exact rendererTrans normal (rendererImp (rendererNeg left) right)
  | hall n body ih =>
      intro names x u reserve boundFresh
      let rewritten := Semiformula.rewAux (freeRewrite x (Rew.bShift u)) body
      let avoided := rewritten.fvarList ++ reserve
      let z := commonRendererLabel names body x (readTerm names u) avoided
      have fresh := commonRendererLabel_fresh names body x (readTerm names u) avoided
      have targetFree : ¬ rewritten.FVar? z := by
        intro occurs
        exact fresh.2.2.2.2 (List.mem_append.mpr
          (Or.inl (Semiformula.mem_fvarList_iff_fvar?.mpr occurs)))
      have liftedFresh : ∀ i, (z :> names) i ≠ x := by
        intro i
        cases i using Fin.cases with
        | zero => exact fresh.1
        | succ i => exact boundFresh i
      have bodyComparison := ih (z :> names) x (Rew.bShift u) [] liftedFresh
      simp only [readTerm_bShift] at bodyComparison
      let sourceToCommon := rendererTrans
        (rendererSymm (preparedSubstitution_change_reserve
          names (.all body) x (readTerm names u) reserve))
        (prepared_all_common names body x (readTerm names u) avoided)
      let targetToCommon :=
        readFormula_all_with_label names rewritten z fresh.2.2.1 targetFree
      have result := rendererTrans sourceToCommon
        (rendererTrans (rendererAll z bodyComparison) (rendererSymm targetToCommon))
      simpa only [formula_freeRewrite_all] using result
  | hexs n body ih =>
      intro names x u reserve boundFresh
      let rewritten := Semiformula.rewAux (freeRewrite x (Rew.bShift u)) body
      let avoided := rewritten.fvarList ++ reserve
      let z := commonRendererLabel names body x (readTerm names u) avoided
      have fresh := commonRendererLabel_fresh names body x (readTerm names u) avoided
      have targetFree : ¬ rewritten.FVar? z := by
        intro occurs
        exact fresh.2.2.2.2 (List.mem_append.mpr
          (Or.inl (Semiformula.mem_fvarList_iff_fvar?.mpr occurs)))
      have liftedFresh : ∀ i, (z :> names) i ≠ x := by
        intro i
        cases i using Fin.cases with
        | zero => exact fresh.1
        | succ i => exact boundFresh i
      have bodyComparison := ih (z :> names) x (Rew.bShift u) [] liftedFresh
      simp only [readTerm_bShift] at bodyComparison
      let sourceToCommon := rendererTrans
        (rendererSymm (preparedSubstitution_change_reserve
          names (.exs body) x (readTerm names u) reserve))
        (prepared_exists_common names body x (readTerm names u) avoided)
      let targetToCommon :=
        readFormula_exists_with_label names rewritten z fresh.2.2.1 targetFree
      have result := rendererTrans sourceToCommon
        (rendererTrans (rendererExists z bodyComparison) (rendererSymm targetToCommon))
      simpa only [formula_freeRewrite_exists] using result

end EFA1.FoundationSyntax