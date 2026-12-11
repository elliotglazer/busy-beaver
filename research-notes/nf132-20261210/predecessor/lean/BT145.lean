import ModelCore145

namespace Forward.Fn
open Quine
attribute [class] Forward.Ops
variable {M : Type} [A : Ops M]
abbrev App := A.app
abbrev TT := A.yes
abbrev FF := A.no
abbrev IsSet := A.isSet
abbrev Mem := A.mem
abbrev scons {α : Type} := @push α
theorem set_ext {x y : M} : IsSet x → IsSet y → (∀ z, Mem z x ↔ Mem z y) → x=y := A.set_ext

/-- This semantic form of BT is closed under all shifted substitutions.
    Its proof object takes typed substitutions in any larger context. -/
structure BT (Γ : List Nat) (R : Env M → Prop) : Prop where
  ok : ∀ {γ : Types} (d : Nat) (v : Env M → Env M),
    (∀ i a, Γ[i]? = some a → Build A γ (d+a+2) (fun e => v e i)) →
    Truth A γ (fun e => R (v e))

namespace BT
variable {Γ : List Nat} {R S : Env M → Prop}

theorem congr (p : BT Γ R) (e : ∀ v, R v ↔ S v) : BT Γ S :=
  ⟨fun d v h => (p.ok d v h).congr fun _ => e _⟩
protected theorem not (p : BT Γ R) : BT Γ (fun v => ¬R v) :=
  ⟨fun d v h => (p.ok d v h).neg⟩
protected theorem and (p : BT Γ R) (q : BT Γ S) : BT Γ (fun v => R v ∧ S v) :=
  ⟨fun d v h => (p.ok d v h).and (q.ok d v h)⟩
protected theorem or (p : BT Γ R) (q : BT Γ S) : BT Γ (fun v => R v ∨ S v) :=
  ⟨fun d v h => (p.ok d v h).or (q.ok d v h)⟩
protected theorem imp (p : BT Γ R) (q : BT Γ S) : BT Γ (fun v => R v → S v) :=
  (p.and q.not).not.congr fun _ => by grind
protected theorem iff (p : BT Γ R) (q : BT Γ S) : BT Γ (fun v => R v ↔ S v) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by grind

protected theorem all (t : Nat) (p : BT (t :: Γ) R) : BT Γ (fun v => ∀ x, R (scons x v)) := by
  constructor
  intro γ d v h
  let w (e : Env M) := scons (e 0) (v (fun i => e (i+1)))
  have e : Truth A (push (d+t+1) γ) (fun e => R (w e)) := by
    apply p.ok d w
    intro i a ha
    cases i with
    | zero =>
      have ta : t = a := Option.some.inj ha
      subst a
      exact .vr 0 0
    | succ i => exact (h i a ha).weaken _
  exact Truth.all (d+t+1) e

protected theorem ex (t : Nat) (p : BT (t :: Γ) R) : BT Γ (fun v => ∃ x, R (scons x v)) :=
  ((p.not.all t).not).congr fun _ => not_forall_not

theorem eq (i j a : Nat) (hi : Γ[i]? = some a) (hj : Γ[j]? = some a) :
    BT Γ (fun v : Env M => v i = v j) :=
  ⟨fun _ _ h => Truth.eq (h i _ hi) (h j _ hj)⟩

theorem app (i j k a : Nat) (hi : Γ[i]? = some (a + 1)) (hj : Γ[j]? = some a)
    (hk : Γ[k]? = some a) : BT Γ (fun v : Env M => App (v i) (v j) = v k) :=
  ⟨fun _ _ h => Truth.eq ((h i _ hi).app (h j _ hj)) (h k _ hk)⟩

theorem isSet (i a : Nat) (hi : Γ[i]? = some (a+1)) :
    BT Γ (fun v : Env M => IsSet (v i)) :=
  ⟨fun _ _ h => Truth.isSet (h i _ hi)⟩

theorem mem (i j a : Nat) (hi : Γ[i]? = some a) (hj : Γ[j]? = some (a+1)) :
    BT Γ (fun v : Env M => Mem (v i) (v j)) :=
  ⟨fun _ _ h => Truth.mem (h i _ hi) (h j _ hj)⟩

theorem comp {Γ' : List Nat} (p : BT Γ R) (f : Nat → Nat) (c : Nat)
    (hf : ∀ i (h : i < Γ.length), Γ'[f i]? = some (Γ[i] + c)) :
    BT Γ' (fun v => R (fun i => v (f i))) := by
  constructor
  intro γ d v h
  apply p.ok (d+c) (fun e i => v e (f i))
  intro i a h'
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h'
  rw [show d+c+Γ[i]+2 = d+(Γ[i]+c)+2 by omega]
  exact h _ _ (hf i hi)

theorem const (p : Prop) : BT Γ (fun _ : Env M => p) :=
  ⟨fun _ _ _ _ => Build.par _⟩

theorem tru : BT Γ (fun _ : Env M => True) := const True

theorem set {t : Nat} (p : BT (t :: Γ) R) (q : Env M) :
    ∃ y : M, IsSet y ∧ ∀ x, Mem x y ↔ R (scons x q) := by
  have e : Truth A (push (0+t+1) (fun _ => 0)) (fun e => R (scons (e 0) q)) := by
    apply p.ok 0 (fun e => scons (e 0) q)
    intro i a ha
    cases i with
    | zero =>
      have ta : t = a := Option.some.inj ha
      subst a
      exact .vr 0 0
    | succ i => exact .par _
  exact e.collect q

end BT

def UnivInfinite (r : M → M → Prop) : Prop :=
  ∃ F, (∀ e, (∀ z, ¬r z e) → r e F) ∧
    (∀ a, r a F → ∀ b a', (∀ z, r z a' ↔ r z a ∨ z=b) → r a' F) ∧
    (∀ u, (∀ z, r z u) → ¬r u F)

#print axioms BT.set
end Forward.Fn
