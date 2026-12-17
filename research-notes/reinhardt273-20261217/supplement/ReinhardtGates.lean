import Init

/-!
# The changed Reinhardt clauses on the extensional quotient

This file concerns the ordinary relational interpretation of R273.
It starts after passage to the equality quotient, extraction of the
conjuncts, detachment of the pure inclusion instance and removal of
vacuous binders. It does not formalize these earlier steps.
-/

namespace Reinhardt273

/-- The arithmetic constructor shared by the six tags of the emitter. -/
def constructorCode (i x y : Nat) : Nat :=
  6 * ((y + x) * (y + x + 1) / 2 + x) + 6 + i

/-- Check the actual membership, implication and quantifier codes of theta. -/
theorem inclusion_code :
    constructorCode 1
      (constructorCode 0 (constructorCode 2 1 2) (constructorCode 2 0 2)) 2 =
    957528259 := by
  rfl

/-- The reordered graph congruence clause is propositionally equivalent. -/
theorem graph_congruence_iff (X Y E : Prop) :
    ((Y → ¬ X) → E) ↔ ((X → ¬ Y) → E) :=
  ⟨fun h f => h (fun y x => f x y), fun h f => h (fun x y => f y x)⟩

/-- Swapping the subset premises of extensionality preserves the gate. -/
theorem swap_premises_iff (A B C : Prop) :
    (A → B → C) ↔ (B → A → C) :=
  ⟨fun h b a => h a b, fun h a b => h b a⟩

/-- The two universally closed purity rules have the same instances. -/
theorem purity_implication_iff (P : Nat → Prop) (imp : Nat → Nat → Nat) :
    (∀ d h, P d → P h → P (imp h d)) ↔
    (∀ d h, P d → P h → P (imp d h)) :=
  ⟨fun f d h pd ph => f h d ph pd, fun f d h pd ph => f h d ph pd⟩

variable {α : Type} (mem J : α → α → Prop)

/-- The literal pure matrix after the two-slot restriction. -/
def inclusion (x y : α) : Prop :=
  ∀ z, ¬mem z y → ¬mem z x

/-- In the negative presentation of equality, the new graph clauses
recover functionality and give exactly the predecessor's nonidentity test.

The antecedents are the printed Ext' and JTot' and the detached
two-slot inclusion instance. The graph is a relation on equality
classes, with no unique-output assumption. -/
theorem graph_recovery
    (ext : ∀ d h, inclusion mem h d → inclusion mem d h → ¬ (d ≠ h))
    (total : ∀ a, ¬ ∀ h, ¬ J a h)
    (pelem : ∀ x w y z, inclusion mem x w → J x y → J w z →
      ∀ u v, ¬ inclusion mem u v → ¬ (y ≠ u) → v ≠ z) :
    (∀ a d h, J a d → J a h → ¬ (d ≠ h)) ∧
    ((¬ ∀ h a, ¬ J a h → a ≠ h) ↔ (¬ ∀ a d, J a d → ¬ (a ≠ d))) := by
  have image (x y z : α) (hxy : J x y) (hxz : J x z) :
      inclusion mem y z := by
    intro t htz hty
    exact pelem x x y z (fun _ h => h) hxy hxz y z
      (fun s => s t htz hty) (fun ne => ne rfl) rfl
  have unique (a d h : α) (had : J a d) (hah : J a h) : ¬ (d ≠ h) :=
    ext d h (image a h d hah had) (image a d h had hah)
  refine ⟨unique, ?_, ?_⟩
  · intro moved fixed
    apply moved
    intro h a missing eq
    subst h
    apply total a
    intro y hay
    apply fixed a y hay
    intro e
    subst y
    exact missing hay
  · intro moved fixed
    apply moved
    intro a d had ne
    exact fixed a a (fun haa => unique a a d haa had ne) rfl

end Reinhardt273
