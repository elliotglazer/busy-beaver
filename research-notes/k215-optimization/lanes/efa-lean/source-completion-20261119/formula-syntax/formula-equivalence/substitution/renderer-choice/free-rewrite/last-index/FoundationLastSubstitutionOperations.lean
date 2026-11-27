module
public import Champion.EFA303.Proof.FoundationFreeRewriteOperations

/-!
Exact atom comparison for removal of the last bound index. The source has one
more bound variable than the replacement. This pending source packet imports
the uncompiled free-rewrite infrastructure, not a frozen champion endpoint.
-/

@[expose] public section
namespace EFA1.FoundationSyntax
open FFL.FirstOrder (Rew Semiterm Semiformula)
open EFA1.Proof.BoundNameNormalization
open EFA1.Proof.NamedContextCongruence

/-- Normalization leaves atoms unchanged, so its actual substitution result
is the atom obtained by Foundation's literal last-index substitution. -/
theorem normalSubst_readAtom_substLast {n k : Nat} (names : Fin n → Nat)
    (x : Nat) (u : FTerm n) (r : RelationSymbol k)
    (ts : Fin k → FTerm (n + 1)) (reserve : List Nat)
    (boundFresh : ∀ i, names i ≠ x)
    (freeFresh : ¬ (Semiformula.rel r ts).FVar? x) :
    (normalSubstResult (readAtom (names <: x) r ts) x
      (readTerm names u) reserve).val =
      readAtom names r (fun i => Rew.subst (Semiterm.bvar <: u) (ts i)) := by
  have normal :
      (normalize (readAtom (names <: x) r ts)
        (normalSubstForbidden x (readTerm names u) reserve)).result =
          readAtom (names <: x) r ts := by
    cases r <;> rfl
  apply Option.some.inj
  apply (normalSubstResult (readAtom (names <: x) r ts) x
    (readTerm names u) reserve).property.symm.trans
  rw [normal]
  exact readAtom_subst_last names x u r ts boundFresh freeFresh

end EFA1.FoundationSyntax