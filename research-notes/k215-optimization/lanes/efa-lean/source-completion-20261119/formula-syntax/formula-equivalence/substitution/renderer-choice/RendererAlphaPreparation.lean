module
public import Champion.EFA303.Proof.FoundationPreparedSubstitution

/-!
Finite proof combinators and paid alpha conversion of an actual normalized
substitution result. No renderer comparison is an input to these constructions.
Source-only; not elaborated.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open EFA1.Syntax
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.NamedContextCongruence

def rendererTrans {a b c : Formula}
    (p : Derivation (.imp a b) × Derivation (.imp b a))
    (q : Derivation (.imp b c) × Derivation (.imp c b)) :
    Derivation (.imp a c) × Derivation (.imp c a) :=
  ⟨compose p.1 q.1, compose q.2 p.2⟩

def rendererSymm {a b : Formula}
    (p : Derivation (.imp a b) × Derivation (.imp b a)) :
    Derivation (.imp b a) × Derivation (.imp a b) := ⟨p.2, p.1⟩

def rendererNeg {a b : Formula}
    (p : Derivation (.imp a b) × Derivation (.imp b a)) :
    Derivation (.imp (EFA1.neg a) (EFA1.neg b)) ×
      Derivation (.imp (EFA1.neg b) (EFA1.neg a)) :=
  ⟨negateImplication p.2, negateImplication p.1⟩

def rendererImp {a a' b b' : Formula}
    (p : Derivation (.imp a a') × Derivation (.imp a' a))
    (q : Derivation (.imp b b') × Derivation (.imp b' b)) :
    Derivation (.imp (.imp a b) (.imp a' b')) ×
      Derivation (.imp (.imp a' b') (.imp a b)) :=
  ⟨impCongr a a' b b' p.2 q.1, impCongr a' a b' b p.1 q.2⟩

def rendererAll (label : Nat) {a b : Formula}
    (p : Derivation (.imp a b) × Derivation (.imp b a)) :
    Derivation (.imp (.all label a) (.all label b)) ×
      Derivation (.imp (.all label b) (.all label a)) :=
  ⟨allCongr label a b p.1, allCongr label b a p.2⟩

def rendererExists (label : Nat) {a b : Formula}
    (p : Derivation (.imp a b) × Derivation (.imp b a)) :
    Derivation (.imp (EFA1.existsFormula label a) (EFA1.existsFormula label b)) ×
      Derivation (.imp (EFA1.existsFormula label b) (EFA1.existsFormula label a)) :=
  rendererNeg (rendererAll label (rendererNeg p))

def rendererConj {a a' b b' : Formula}
    (p : Derivation (.imp a a') × Derivation (.imp a' a))
    (q : Derivation (.imp b b') × Derivation (.imp b' b)) :
    Derivation (.imp (EFA1.conj a b) (EFA1.conj a' b')) ×
      Derivation (.imp (EFA1.conj a' b') (EFA1.conj a b)) :=
  rendererNeg (rendererImp p (rendererNeg q))

/-- Every formula name is either free or a binding label, in the precise
absence form needed by the existing finite alpha producers. -/
theorem formulaNames_absent_of_free_bound (a : Formula) (z : Nat)
    (free : z ∉ freeVars a) (bound : z ∉ boundNames a) :
    z ∉ formulaNames a := by
  revert free bound
  induction a with
  | falsum => intro free bound; exact free
  | eq t u => intro free bound; exact free
  | lt t u => intro free bound; exact free
  | imp a b iha ihb =>
      intro free bound
      exact List.not_mem_append
        (iha (fun h => free (List.mem_append.mpr (Or.inl h)))
          (fun h => bound (List.mem_append.mpr (Or.inl h))))
        (ihb (fun h => free (List.mem_append.mpr (Or.inr h)))
          (fun h => bound (List.mem_append.mpr (Or.inr h))))
  | all label a ih =>
      intro free bound
      have different : z ≠ label := fun same =>
        bound (List.mem_cons.mpr (Or.inl same))
      have bodyFree : z ∉ freeVars a := fun occurs =>
        free (List.mem_filter.mpr ⟨occurs, bne_iff_ne.mpr different⟩)
      have bodyBound : z ∉ boundNames a := fun occurs =>
        bound (List.mem_cons.mpr (Or.inr occurs))
      exact List.not_mem_cons_of_ne_of_not_mem different (ih bodyFree bodyBound)

/-- Alpha conversion to the actual prepared result, with only ordinary free
freshness of the new label. All internal binding labels are normalized first. -/
def alphaNormalAll (a : Formula) (old fresh : Nat) (reserve : List Nat)
    (different : old ≠ fresh) (free : fresh ∉ freeVars a) :
    Derivation (.imp (.all old a)
      (.all fresh (normalSubstResult a old (.var fresh) reserve).val)) ×
    Derivation (.imp (.all fresh (normalSubstResult a old (.var fresh) reserve).val)
      (.all old a)) :=
  let normal := normalize a (normalSubstForbidden old (.var fresh) reserve)
  let result := normalSubstResult a old (.var fresh) reserve
  let freeNormal : fresh ∉ freeVars normal.result := fun occurs =>
    free ((EFA1.Proof.NormalizationFreeVars.mem_freeVars_normalize_iff
      a (normalSubstForbidden old (.var fresh) reserve) fresh).mp occurs)
  let boundNormal : fresh ∉ boundNames normal.result := fun occurs =>
    normalSubst_boundFresh a old (.var fresh) reserve fresh occurs
      (List.mem_singleton_self fresh)
  let allNamesFresh := formulaNames_absent_of_free_bound normal.result fresh freeNormal boundNormal
  ⟨compose (allCongr old a normal.result normal.forward)
      (EFA1.Proof.NamedAlpha.alphaForward normal.result result.val old fresh
        allNamesFresh result.property),
    compose (EFA1.Proof.NamedAlpha.alphaBackward normal.result result.val old fresh
      different allNamesFresh result.property)
      (allCongr old normal.result a normal.backward)⟩

/-- The existential alpha producer consumes the same actual all/neg proof data. -/
def alphaNormalExists (a : Formula) (old fresh : Nat) (reserve : List Nat)
    (different : old ≠ fresh) (free : fresh ∉ freeVars a) :
    Derivation (.imp (EFA1.existsFormula old a)
      (EFA1.existsFormula fresh (normalSubstResult a old (.var fresh) reserve).val)) ×
    Derivation (.imp (EFA1.existsFormula fresh (normalSubstResult a old (.var fresh) reserve).val)
      (EFA1.existsFormula old a)) := by
  have negativeFresh : fresh ∉ freeVars (EFA1.neg a) := by
    simpa only [EFA1.neg, freeVars, List.append_nil] using free
  have h := alphaNormalAll (EFA1.neg a) old fresh reserve different negativeFresh
  simp only [normalSubstResult_neg] at h
  exact rendererNeg h

/-- Actual normalized substitution distributes over the frozen conjunction
up to finite proof, with independently selected child binder names. -/
def normalSubst_conj (a b : Formula) (x : Nat) (u : Term)
    (wholeReserve leftReserve rightReserve : List Nat) :
    Derivation (.imp (normalSubstResult (EFA1.conj a b) x u wholeReserve).val
      (EFA1.conj (normalSubstResult a x u leftReserve).val
        (normalSubstResult b x u rightReserve).val)) ×
    Derivation (.imp
      (EFA1.conj (normalSubstResult a x u leftReserve).val
        (normalSubstResult b x u rightReserve).val)
      (normalSubstResult (EFA1.conj a b) x u wholeReserve).val) := by
  have h := normalSubst_imp a (EFA1.neg b) x u wholeReserve leftReserve rightReserve
  simp only [normalSubstResult_neg] at h
  simp only [EFA1.conj, normalSubstResult_neg]
  exact rendererNeg h

end EFA1.FoundationSyntax
