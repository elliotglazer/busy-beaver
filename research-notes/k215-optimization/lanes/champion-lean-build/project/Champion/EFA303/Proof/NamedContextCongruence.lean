module
public import Champion.EFA303.Proof.NamedAlpha

/-!
Finite logical derivations transporting equivalence through named formula contexts.
Source: review/efa1-alpha-substitution-source.txt, sections 2 and 3.
Implication antecedents consume the reverse proof; universal congruence uses SELF.
-/

public section
namespace EFA1.Proof.NamedContextCongruence
open EFA1.Syntax

/-- The K/S derivation of a formula implying itself. -/
def identity (a : Formula) : Derivation (.imp a a) :=
  Derivation.mp (Derivation.k a a)
    (Derivation.mp (Derivation.k a (.imp a a))
      (Derivation.s a (.imp a a) a))

private def prepend (a : Formula) {b : Formula} (p : Derivation b) :
    Derivation (.imp a b) :=
  Derivation.mp p (Derivation.k b a)

private def applyUnder {a b c : Formula}
    (p : Derivation (.imp a (.imp b c))) (q : Derivation (.imp a b)) :
    Derivation (.imp a c) :=
  Derivation.mp q (Derivation.mp p (Derivation.s a b c))

/-- Compose two actual implication proofs using only K, S and MP. -/
def compose {a b c : Formula}
    (p : Derivation (.imp a b)) (q : Derivation (.imp b c)) :
    Derivation (.imp a c) :=
  applyUnder (prepend a q) p

private def mapConsequent (a b c : Formula) (q : Derivation (.imp b c)) :
    Derivation (.imp (.imp a b) (.imp a c)) :=
  Derivation.mp (prepend a q) (Derivation.s a b c)

private def mapAntecedent (a a' b : Formula) (p : Derivation (.imp a' a)) :
    Derivation (.imp (.imp a b) (.imp a' b)) :=
  let lifted : Derivation
      (.imp (.imp a b) (.imp (.imp a' a) (.imp a' b))) :=
    compose (Derivation.k (.imp a b) a') (Derivation.s a' a b)
  applyUnder lifted (prepend (.imp a b) p)

/-- Implication congruence consumes its antecedent proof contravariantly. -/
def impCongr (a a' b b' : Formula)
    (contra : Derivation (.imp a' a)) (covariant : Derivation (.imp b b')) :
    Derivation (.imp (.imp a b) (.imp a' b')) :=
  compose (mapConsequent a b b' covariant) (mapAntecedent a a' b' contra)

/-- Universal congruence derives the required export freshness from its own binder. -/
def allCongr (i : Nat) (a b : Formula) (p : Derivation (.imp a b)) :
    Derivation (.imp (.all i a) (.all i b)) :=
  let specialized : Derivation (.imp (.all i a) a) :=
    Derivation.instantiate i a a (.var i) (subst_self a i)
  let body : Derivation (.imp (.all i a) b) := compose specialized p
  Derivation.mp (Derivation.generalize i body)
    (Derivation.exportImp i (.all i a) b (not_free_all_self i a))

/-- A formula with one distinguished occurrence replaced by a hole. -/
inductive Context where
  | hole
  | impLeft (body : Context) (right : Formula)
  | impRight (left : Formula) (body : Context)
  | all (index : Nat) (body : Context)

/-- Fill exactly the distinguished occurrence; the surrounding syntax is unchanged. -/
@[expose] def Context.fill : Context → Formula → Formula
  | .hole, a => a
  | .impLeft body right, a => .imp (body.fill a) right
  | .impRight left body, a => .imp left (body.fill a)
  | .all i body, a => .all i (body.fill a)

/-- Structural finite proof transport through every one-hole formula context. -/
def contextCongr (context : Context) (a b : Formula)
    (forward : Derivation (.imp a b)) (backward : Derivation (.imp b a)) :
    Derivation (.imp (context.fill a) (context.fill b)) ×
      Derivation (.imp (context.fill b) (context.fill a)) :=
  match context with
  | .hole => ⟨forward, backward⟩
  | .impLeft body right =>
      let proofs := contextCongr body a b forward backward
      ⟨impCongr (body.fill a) (body.fill b) right right proofs.2 (identity right),
        impCongr (body.fill b) (body.fill a) right right proofs.1 (identity right)⟩
  | .impRight left body =>
      let proofs := contextCongr body a b forward backward
      ⟨impCongr left left (body.fill a) (body.fill b) (identity left) proofs.1,
        impCongr left left (body.fill b) (body.fill a) (identity left) proofs.2⟩
  | .all i body =>
      let proofs := contextCongr body a b forward backward
      ⟨allCongr i (body.fill a) (body.fill b) proofs.1,
        allCongr i (body.fill b) (body.fill a) proofs.2⟩

/-- Place the proved fresh alpha conversion inside any named formula context. -/
def alphaInContext (context : Context) (a b : Formula) (x y : Nat)
    (hne : x ≠ y) (fresh : y ∉ formulaNames a)
    (success : subst? a x (.var y) = some b) :
    Derivation (.imp (context.fill (.all x a)) (context.fill (.all y b))) ×
      Derivation (.imp (context.fill (.all y b)) (context.fill (.all x a))) :=
  contextCongr context (.all x a) (.all y b)
    (NamedAlpha.alphaForward a b x y fresh success)
    (NamedAlpha.alphaBackward a b x y hne fresh success)

end EFA1.Proof.NamedContextCongruence
