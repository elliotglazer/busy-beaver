module
public import Champion.EFA303.Proof.RendererAmbientTerms

/-!
Arbitrary ambient-label renaming, proved on all Foundation formula constructors.
Quantifier choices are constructed locally from the strictly smaller body's
induction result, actual normalized alpha proofs, and one computed fresh label.
No renderer-choice or desired substitution comparison is supplied as an input.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Semiformula)
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.NamedContextCongruence

/-- Replace the named image of every ambient index labelled x by y.
Actual source free x is excluded, because ambient renaming must leave actual
Foundation free variables unchanged. Names may repeat; y may collide with other
ambient/free names. All capture avoidance and binder choices are paid below. -/
def readFormula_renameAmbient {n : Nat} (names : Fin n → Nat) (φ : FFormula n)
    (x y : Nat) (reserve : List Nat) (free : ¬ φ.FVar? x) :
    Derivation (.imp (normalSubstResult (readFormula names φ) x (.var y) reserve).val
      (readFormula (renameLabels names x y) φ)) ×
    Derivation (.imp (readFormula (renameLabels names x y) φ)
      (normalSubstResult (readFormula names φ) x (.var y) reserve).val) := by
  revert free
  revert names x y reserve
  induction φ using Semiformula.rec' with
  | hverum =>
      intro names x y reserve free
      simpa only [readFormula, normalSubstResult_falsum] using
        normalSubst_imp .falsum .falsum x (.var y) reserve [] []
  | hfalsum =>
      intro names x y reserve free
      simp only [readFormula, normalSubstResult_falsum]
      exact ⟨identity .falsum, identity .falsum⟩
  | hrel n k r ts =>
      intro names x y reserve free
      have atom := normalSubst_readAtom_ambient names x y r ts reserve free
      simp only [readFormula, atom]
      exact ⟨identity (readAtom (renameLabels names x y) r ts),
        identity (readAtom (renameLabels names x y) r ts)⟩
  | hnrel n k r ts =>
      intro names x y reserve free
      have atomFree : ¬ (Semiformula.rel r ts).FVar? x := by
        intro occurs
        exact free (Semiformula.fvar?_nrel.mpr (Semiformula.fvar?_rel.mp occurs))
      have atom := normalSubst_readAtom_ambient names x y r ts reserve atomFree
      simp only [readFormula, normalSubstResult_neg, atom]
      exact ⟨identity (EFA1.neg (readAtom (renameLabels names x y) r ts)),
        identity (EFA1.neg (readAtom (renameLabels names x y) r ts))⟩
  | hand n a b iha ihb =>
      intro names x y reserve free
      have leftFree : ¬ a.FVar? x := fun occurs =>
        free ((Semiformula.fvar?_and x a b).mpr (Or.inl occurs))
      have rightFree : ¬ b.FVar? x := fun occurs =>
        free ((Semiformula.fvar?_and x a b).mpr (Or.inr occurs))
      let left := iha names x y [] leftFree
      let right := ihb names x y [] rightFree
      exact rendererTrans
        (normalSubst_conj (readFormula names a) (readFormula names b)
          x (.var y) reserve [] [])
        (rendererConj left right)
  | hor n a b iha ihb =>
      intro names x y reserve free
      have leftFree : ¬ a.FVar? x := fun occurs =>
        free ((Semiformula.fvar?_or x a b).mpr (Or.inl occurs))
      have rightFree : ¬ b.FVar? x := fun occurs =>
        free ((Semiformula.fvar?_or x a b).mpr (Or.inr occurs))
      let left := iha names x y [] leftFree
      let right := ihb names x y [] rightFree
      have normal := normalSubst_imp (EFA1.neg (readFormula names a))
        (readFormula names b) x (.var y) reserve [] []
      simp only [normalSubstResult_neg] at normal
      exact rendererTrans normal (rendererImp (rendererNeg left) right)
  | hall n body ih =>
      intro names x y reserve free
      let targetNames := renameLabels names x y
      let oldA := binderName names body
      let oldB := binderName targetNames body
      let A := readFormula (oldA :> names) body
      let B := readFormula (oldB :> targetNames) body
      let z := freshName (x :: y :: oldA :: oldB :: (freeVars A ++ freeVars B))
      have avoided :
          z ≠ x ∧ z ≠ y ∧ z ≠ oldA ∧ z ≠ oldB ∧
            z ∉ freeVars A ∧ z ∉ freeVars B := by
        simpa only [List.mem_cons, List.mem_append, not_or] using
          freshName_not_mem (x :: y :: oldA :: oldB :: (freeVars A ++ freeVars B))
      have freshReplacement : z ∉ termVars (.var y) := by
        simpa only [termVars, List.mem_singleton] using avoided.2.1
      have leftNames : renameLabels (oldA :> names) oldA z = z :> names :=
        renameLabels_head names oldA z (fun i => Ne.symm (binderName_ne names body i))
      have leftBody := ih (oldA :> names) oldA z [] (binderName_not_free names body)
      simp only [leftNames] at leftBody
      let leftChoice :=
        rendererTrans
          (alphaNormalAll A oldA z [] (Ne.symm avoided.2.2.1) avoided.2.2.2.2.1)
          (rendererAll z leftBody)
      have rightNames : renameLabels (oldB :> targetNames) oldB z = z :> targetNames :=
        renameLabels_head targetNames oldB z
          (fun i => Ne.symm (binderName_ne targetNames body i))
      have rightBody := ih (oldB :> targetNames) oldB z []
        (binderName_not_free targetNames body)
      simp only [rightNames] at rightBody
      let rightChoice :=
        rendererTrans
          (alphaNormalAll B oldB z [] (Ne.symm avoided.2.2.2.1) avoided.2.2.2.2.2)
          (rendererAll z rightBody)
      let source : Formula := .all oldA A
      let target : Formula := .all oldB B
      let common : Formula := .all z (readFormula (z :> names) body)
      let normalizedChoice :=
        (normalSubstituteImplication source common leftChoice.1 x (.var y) reserve [],
          normalSubstituteImplication common source leftChoice.2 x (.var y) [] reserve)
      have bodyFree : ¬ body.FVar? x := free
      have renamedBody := ih (z :> names) x y [] bodyFree
      have bodyNames : renameLabels (z :> names) x y = z :> targetNames :=
        renameLabels_cons_of_ne names z x y avoided.1
      simp only [bodyNames] at renamedBody
      let acrossBinder := normalSubst_all (readFormula (z :> names) body)
        z x (.var y) [] [] avoided.1 freshReplacement
      change Derivation (.imp (normalSubstResult source x (.var y) reserve).val target) ×
        Derivation (.imp target (normalSubstResult source x (.var y) reserve).val)
      exact rendererTrans
        (rendererTrans (rendererTrans normalizedChoice acrossBinder) (rendererAll z renamedBody))
        (rendererSymm rightChoice)
  | hexs n body ih =>
      intro names x y reserve free
      let targetNames := renameLabels names x y
      let oldA := binderName names body
      let oldB := binderName targetNames body
      let A := readFormula (oldA :> names) body
      let B := readFormula (oldB :> targetNames) body
      let z := freshName (x :: y :: oldA :: oldB :: (freeVars A ++ freeVars B))
      have avoided :
          z ≠ x ∧ z ≠ y ∧ z ≠ oldA ∧ z ≠ oldB ∧
            z ∉ freeVars A ∧ z ∉ freeVars B := by
        simpa only [List.mem_cons, List.mem_append, not_or] using
          freshName_not_mem (x :: y :: oldA :: oldB :: (freeVars A ++ freeVars B))
      have freshReplacement : z ∉ termVars (.var y) := by
        simpa only [termVars, List.mem_singleton] using avoided.2.1
      have leftNames : renameLabels (oldA :> names) oldA z = z :> names :=
        renameLabels_head names oldA z (fun i => Ne.symm (binderName_ne names body i))
      have leftBody := ih (oldA :> names) oldA z [] (binderName_not_free names body)
      simp only [leftNames] at leftBody
      let leftChoice :=
        rendererTrans
          (alphaNormalExists A oldA z [] (Ne.symm avoided.2.2.1) avoided.2.2.2.2.1)
          (rendererExists z leftBody)
      have rightNames : renameLabels (oldB :> targetNames) oldB z = z :> targetNames :=
        renameLabels_head targetNames oldB z
          (fun i => Ne.symm (binderName_ne targetNames body i))
      have rightBody := ih (oldB :> targetNames) oldB z []
        (binderName_not_free targetNames body)
      simp only [rightNames] at rightBody
      let rightChoice :=
        rendererTrans
          (alphaNormalExists B oldB z [] (Ne.symm avoided.2.2.2.1) avoided.2.2.2.2.2)
          (rendererExists z rightBody)
      let source : Formula := EFA1.existsFormula oldA A
      let target : Formula := EFA1.existsFormula oldB B
      let common : Formula := EFA1.existsFormula z (readFormula (z :> names) body)
      let normalizedChoice :=
        (normalSubstituteImplication source common leftChoice.1 x (.var y) reserve [],
          normalSubstituteImplication common source leftChoice.2 x (.var y) [] reserve)
      have bodyFree : ¬ body.FVar? x := free
      have renamedBody := ih (z :> names) x y [] bodyFree
      have bodyNames : renameLabels (z :> names) x y = z :> targetNames :=
        renameLabels_cons_of_ne names z x y avoided.1
      simp only [bodyNames] at renamedBody
      let acrossBinder := normalSubst_exists (readFormula (z :> names) body)
        z x (.var y) [] [] avoided.1 freshReplacement
      change Derivation (.imp (normalSubstResult source x (.var y) reserve).val target) ×
        Derivation (.imp target (normalSubstResult source x (.var y) reserve).val)
      exact rendererTrans
        (rendererTrans (rendererTrans normalizedChoice acrossBinder) (rendererExists z renamedBody))
        (rendererSymm rightChoice)

end EFA1.FoundationSyntax
