module
public import Champion.PRA243.Proof.EquationCompiler.TermGoodstein

/-! Finite equation derivations on the frozen Function/Term carriers.
This is an explicitly intermediate proof grammar, not StandardPRA.Derivation.
The full StandardPRA-to-equations translation remains a separate obligation.
All finite equation constructors, including actual Goodstein premise trees,
are consumed below. No PREM constructor, semantic oracle or choice extraction. -/

@[expose] public section
namespace PRA243.EquationCompiler
open PRA243.Horn
open PRA243.StandardPRA (finCase fzero)
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- An intermediate finite source proof. DEF retains the exact frozen Prop
certificate. The last rule is the calibrated three-premise rule, including
zero parameters through the proved dummy adapter, not full QF induction. -/
inductive EquationDerivation : {n : Nat} → StandardPRA.Term n → StandardPRA.Term n → Type where
  | defining {n : Nat} {s t : StandardPRA.Term n} (d : StandardPRA.DefiningEquation s t) :
      EquationDerivation s t
  | refl {n : Nat} (t : StandardPRA.Term n) : EquationDerivation t t
  | symm {n : Nat} {s t : StandardPRA.Term n} (p : EquationDerivation s t) :
      EquationDerivation t s
  | trans {n : Nat} {s t u : StandardPRA.Term n}
      (p : EquationDerivation s t) (q : EquationDerivation t u) : EquationDerivation s u
  | congr {n a : Nat} (f : StandardPRA.Function a) (as bs : Fin a → StandardPRA.Term n)
      (p : ∀ i, EquationDerivation (as i) (bs i)) :
      EquationDerivation (.app f as) (.app f bs)
  | subst {n m : Nat} {s t : StandardPRA.Term n} (p : EquationDerivation s t)
      (sigma : Fin n → StandardPRA.Term m) : EquationDerivation (s.subst sigma) (t.subst sigma)
  | goodstein {n : Nat} (f g : StandardPRA.Term (n + 1)) (w : StandardPRA.Term (n + 2))
      (sameBase : EquationDerivation (f.subst goodsteinBase) (g.subst goodsteinBase))
      (leftStep : EquationDerivation (f.subst goodsteinStep) (w.subst (goodsteinUpdate f)))
      (rightStep : EquationDerivation (w.subst (goodsteinUpdate g)) (g.subst goodsteinStep)) :
      EquationDerivation f g

/-- Exact composition of frozen simultaneous substitutions in every context. -/
theorem termSubstCompose {n m l : Nat} (t : StandardPRA.Term n)
    (sigma : Fin n → StandardPRA.Term m) (tau : Fin m → StandardPRA.Term l) :
    (t.subst sigma).subst tau = t.subst (fun i => (sigma i).subst tau) := by
  induction t with
  | var i => rfl
  | app f args ih =>
      apply congrArg (StandardPRA.Term.app f)
      funext i
      exact ih i

/-- The parameter-free base is compiled after a literal empty-context embedding. -/
theorem closedGoodsteinBase (t : StandardPRA.Term 1) :
    (t.subst goodsteinBase).subst (fun i : Fin 0 => (Fin.elim0 i : StandardPRA.Term 1)) =
      t.subst goodsteinBaseZero := by
  rw [termSubstCompose]
  apply congrArg (fun sigma : Fin 1 → StandardPRA.Term 1 => t.subst sigma)
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  exact termSubstZero (fun j : Fin 0 => (Fin.elim0 j : StandardPRA.Term 1))

/-- Finite constructive assembly in Prop; no extraction by Classical.choice. -/
theorem finiteProofFamily : (n : Nat) → (a : Fin n → Type) →
    (∀ i, Nonempty (a i)) → Nonempty (∀ i, a i)
  | 0, _, _ => ⟨fun i => Fin.elim0 i⟩
  | n + 1, a, h => by
      obtain ⟨head⟩ := h fzero
      obtain ⟨tail⟩ := finiteProofFamily n (fun i => a i.succ) (fun i => h i.succ)
      exact ⟨Fin.cases head tail⟩

/-- Compile every finite source equation after any actual simultaneous substitution.
The conclusion stays in Prop because the exact frozen defining certificate does.
The Goodstein case constructs and consumes all three recursive Horn proofs. -/
theorem equationInstance {n k : Nat} {s t : StandardPRA.Term n}
    (p : EquationDerivation s t) (sigma : Fin n → StandardPRA.Term (k + 1)) :
    Nonempty (Derivation (equal (termCode (s.subst sigma)) (termCode (t.subst sigma)))) := by
  revert sigma
  induction p generalizing k with
  | defining d =>
      intro sigma
      exact definingEquationInstance d sigma
  | refl t =>
      intro sigma
      exact ⟨eqRefl (termCode (t.subst sigma))⟩
  | symm p ih =>
      intro sigma
      obtain ⟨earlier⟩ := ih sigma
      exact ⟨eqSymm earlier⟩
  | trans p q ihp ihq =>
      intro sigma
      obtain ⟨leftProof⟩ := ihp sigma
      obtain ⟨rightProof⟩ := ihq sigma
      exact ⟨eqTrans leftProof rightProof⟩
  | congr f as bs ps ih =>
      intro sigma
      obtain ⟨earlier⟩ := finiteProofFamily _
        (fun i => Derivation (equal (termCode ((as i).subst sigma))
          (termCode ((bs i).subst sigma)))) (fun i => ih i sigma)
      exact ⟨termCongruence f (fun i => (as i).subst sigma)
        (fun i => (bs i).subst sigma) earlier⟩
  | subst previous tau ih =>
      intro sigma
      simpa only [termSubstCompose] using ih (fun i => (tau i).subst sigma)
  | @goodstein n f g w sameBase leftStep rightStep ihBase ihLeft ihRight =>
      intro sigma
      cases n with
      | zero =>
          obtain ⟨hb⟩ : Nonempty (Derivation (equal
              (termCode (f.subst goodsteinBaseZero)) (termCode (g.subst goodsteinBaseZero)))) := by
            simpa only [closedGoodsteinBase] using
              ihBase (k := 0) (fun i : Fin 0 => (Fin.elim0 i : StandardPRA.Term 1))
          obtain ⟨hl⟩ : Nonempty (Derivation (equal
              (termCode (f.subst goodsteinStep)) (termCode (w.subst (goodsteinUpdate f))))) := by
            simpa only [termSubstIdentity] using ihLeft (k := 0) StandardPRA.Term.var
          obtain ⟨hr⟩ : Nonempty (Derivation (equal
              (termCode (w.subst (goodsteinUpdate g))) (termCode (g.subst goodsteinStep)))) := by
            simpa only [termSubstIdentity] using ihRight (k := 0) StandardPRA.Term.var
          exact ⟨substituteEquation f g (termGoodsteinZero f g w hb hl hr) sigma⟩
      | succ n =>
          obtain ⟨hb⟩ : Nonempty (Derivation (equal
              (termCode (f.subst goodsteinBase)) (termCode (g.subst goodsteinBase)))) := by
            simpa only [termSubstIdentity] using ihBase (k := n) StandardPRA.Term.var
          obtain ⟨hl⟩ : Nonempty (Derivation (equal
              (termCode (f.subst goodsteinStep)) (termCode (w.subst (goodsteinUpdate f))))) := by
            simpa only [termSubstIdentity] using ihLeft (k := n + 1) StandardPRA.Term.var
          obtain ⟨hr⟩ : Nonempty (Derivation (equal
              (termCode (w.subst (goodsteinUpdate g))) (termCode (g.subst goodsteinStep)))) := by
            simpa only [termSubstIdentity] using ihRight (k := n + 1) StandardPRA.Term.var
          exact ⟨substituteEquation f g (termGoodstein f g w hb hl hr) sigma⟩

/-- The same-context finite compiler consumes the interpreter at identity. -/
theorem equationInContext {k : Nat} {s t : StandardPRA.Term (k + 1)}
    (p : EquationDerivation s t) :
    Nonempty (Derivation (equal (termCode s) (termCode t))) := by
  simpa only [termSubstIdentity] using equationInstance p StandardPRA.Term.var

/-- A closed finite equation proof is compiled through the exact existing dummy convention. -/
theorem closedEquation {s t : StandardPRA.Term 0} (p : EquationDerivation s t) :
    Nonempty (Derivation (equal (closedTermCode s) (closedTermCode t))) := by
  have proof := equationInstance (k := 0) p
    (fun i => StandardPRA.Term.var (Fin.elim0 i : Fin 1))
  simpa only [termSubstVariables, closedTermCode] using proof

end PRA243.EquationCompiler

