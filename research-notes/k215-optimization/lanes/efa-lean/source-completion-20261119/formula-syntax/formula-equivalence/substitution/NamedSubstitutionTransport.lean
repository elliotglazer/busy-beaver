module
public import Champion.EFA303.Proof.FoundationFormulaCapture

/-!
Finite transport through actual capture-avoiding named substitution.
Every chosen normal form is computed from the existing alpha normalizer.
No desired alpha or substitution comparison is accepted as an oracle.
Source-only; not elaborated.
-/

public section
namespace EFA1.FoundationSyntax
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.CaptureAvoidingInstantiation
open EFA1.Proof.NamedContextCongruence

/-- The exact finite names avoided by a chosen alpha normalization. -/
def normalSubstForbidden (x : Nat) (u : Term) (reserve : List Nat) : List Nat :=
  x :: (termVars u ++ reserve)

/-- Actual computed normalized binders avoid every replacement variable. -/
theorem normalSubst_boundFresh (a : Formula) (x : Nat) (u : Term) (reserve : List Nat) :
    ∀ i, i ∈ boundNames (normalize a (normalSubstForbidden x u reserve)).result →
      i ∉ termVars u := by
  intro i bound occurs
  apply (normalize a (normalSubstForbidden x u reserve)).fresh i bound
  exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl occurs)))

/-- Inspect the actual partial substitution on the actual computed normal form. -/
def normalSubstResult (a : Formula) (x : Nat) (u : Term) (reserve : List Nat) :
    {b : Formula //
      subst? (normalize a (normalSubstForbidden x u reserve)).result x u = some b} :=
  substResultOfBoundFresh (normalize a (normalSubstForbidden x u reserve)).result x u
    (normalSubst_boundFresh a x u reserve)

/-- This is the existing prepared readback result at its literal reserved list.
Uniqueness follows from the actual Option result, independently of proof fields. -/
theorem normalSubstResult_eq_prepared {n : Nat} (names : Fin n → Nat)
    (φ : FFormula n) (x : Nat) (u : Term) :
    (normalSubstResult (readFormula names φ) x u
      (φ.fvarList ++ Matrix.toList names)).val =
        (preparedSubstitution names φ x u).val := by
  apply Option.some.inj
  exact (normalSubstResult (readFormula names φ) x u
    (φ.fvarList ++ Matrix.toList names)).property.symm.trans
      (preparedSubstitution names φ x u).property

/-- A finite implication theorem remains a theorem after two ACTUAL successful
named substitutions. GEN and the exact instantiate rule supply the proof. -/
def substituteFiniteImplication (a b a' b' : Formula) (x : Nat) (u : Term)
    (p : Derivation (.imp a b))
    (leftSuccess : subst? a x u = some a')
    (rightSuccess : subst? b x u = some b') :
    Derivation (.imp a' b') :=
  let combined : subst? (.imp a b) x u = some (.imp a' b') := by
    simp only [subst?, leftSuccess, rightSuccess]
    rfl
  let quantified := Derivation.generalize x p
  let specialized := Derivation.instantiate x (.imp a b) (.imp a' b') u combined
  Derivation.mp quantified specialized

/-- Compute two possibly different alpha normal forms, transport the actual
input implication between them, and instantiate their actual successful results. -/
def normalSubstituteImplication (a b : Formula) (p : Derivation (.imp a b))
    (x : Nat) (u : Term) (reserveA reserveB : List Nat) :
    Derivation (.imp (normalSubstResult a x u reserveA).val
      (normalSubstResult b x u reserveB).val) :=
  let left := normalize a (normalSubstForbidden x u reserveA)
  let right := normalize b (normalSubstForbidden x u reserveB)
  let aligned : Derivation (.imp left.result right.result) :=
    compose left.backward (compose p right.forward)
  substituteFiniteImplication left.result right.result
    (normalSubstResult a x u reserveA).val (normalSubstResult b x u reserveB).val
    x u aligned (normalSubstResult a x u reserveA).property
      (normalSubstResult b x u reserveB).property

/-- Different finite reservations can choose different binders. Their actual
substituted results are finitely equivalent, with NO alpha-proof input. -/
def normalSubst_choice (a : Formula) (x : Nat) (u : Term)
    (leftReserve rightReserve : List Nat) :
    Derivation (.imp (normalSubstResult a x u leftReserve).val
      (normalSubstResult a x u rightReserve).val) ×
    Derivation (.imp (normalSubstResult a x u rightReserve).val
      (normalSubstResult a x u leftReserve).val) :=
  ⟨normalSubstituteImplication a a (identity a) x u leftReserve rightReserve,
    normalSubstituteImplication a a (identity a) x u rightReserve leftReserve⟩

/-- The existing normalizer's implication clause leaves falsum unchanged, so
the computed substituted negative formula is literally the negative result. -/
theorem normalSubstResult_neg (a : Formula) (x : Nat) (u : Term)
    (reserve : List Nat) :
    (normalSubstResult (EFA1.neg a) x u reserve).val =
      EFA1.neg (normalSubstResult a x u reserve).val := by
  have success :
      subst? (normalize (EFA1.neg a) (normalSubstForbidden x u reserve)).result x u =
        some (EFA1.neg (normalSubstResult a x u reserve).val) := by
    change subst? (.imp (normalize a (normalSubstForbidden x u reserve)).result .falsum)
      x u = some (.imp (normalSubstResult a x u reserve).val .falsum)
    simp only [subst?, (normalSubstResult a x u reserve).property]
    rfl
  exact Option.some.inj ((normalSubstResult (EFA1.neg a) x u reserve).property.symm.trans success)

/-- Implication normalization may make three different binder choices.
Their actual substituted outputs are compared by computed alpha proofs,
contravariant implication congruence and actual successful substitutions. -/
def normalSubst_imp (a b : Formula) (x : Nat) (u : Term)
    (wholeReserve leftReserve rightReserve : List Nat) :
    Derivation (.imp (normalSubstResult (.imp a b) x u wholeReserve).val
      (.imp (normalSubstResult a x u leftReserve).val
        (normalSubstResult b x u rightReserve).val)) ×
    Derivation (.imp
      (.imp (normalSubstResult a x u leftReserve).val
        (normalSubstResult b x u rightReserve).val)
      (normalSubstResult (.imp a b) x u wholeReserve).val) :=
  let left := normalize a (normalSubstForbidden x u leftReserve)
  let right := normalize b (normalSubstForbidden x u rightReserve)
  let whole := normalize (.imp a b) (normalSubstForbidden x u wholeReserve)
  let pieces : Formula := .imp left.result right.result
  let piecesResult : Formula :=
    .imp (normalSubstResult a x u leftReserve).val (normalSubstResult b x u rightReserve).val
  let piecesSuccess : subst? pieces x u = some piecesResult := by
    simp only [pieces, piecesResult, subst?,
      (normalSubstResult a x u leftReserve).property,
      (normalSubstResult b x u rightReserve).property]
    rfl
  let forward : Derivation (.imp whole.result pieces) :=
    compose whole.backward
      (impCongr a left.result b right.result left.backward right.forward)
  let backward : Derivation (.imp pieces whole.result) :=
    compose (impCongr left.result a right.result b left.forward right.backward)
      whole.forward
  ⟨substituteFiniteImplication whole.result pieces
      (normalSubstResult (.imp a b) x u wholeReserve).val piecesResult
      x u forward (normalSubstResult (.imp a b) x u wholeReserve).property piecesSuccess,
    substituteFiniteImplication pieces whole.result piecesResult
      (normalSubstResult (.imp a b) x u wholeReserve).val
      x u backward piecesSuccess (normalSubstResult (.imp a b) x u wholeReserve).property⟩

end EFA1.FoundationSyntax
