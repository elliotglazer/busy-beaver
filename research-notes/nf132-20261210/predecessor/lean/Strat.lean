import Init

namespace Quine
abbrev Env (V : Type) := Nat → V
abbrev Types := Nat → Nat
def push {V : Type} (x : V) (e : Env V) : Env V
  | 0 => x
  | i + 1 => e i
variable {V : Type} {γ : Types} {i : Nat}

-- Every term is just a variable of its assigned level or a free parameter.
-- A parameter occurrence can always name a fresh free variable.
structure T (V : Type) (γ : Types) (i : Nat) where
  val : Env V → V
  atom : (∃ j, γ j = i ∧ val = fun e => e j) ∨ (∃ a, val = fun _ => a)
instance : CoeFun (T V γ i) fun _ => Env V → V := ⟨T.val⟩
def ix (j : Nat) : T V γ (γ j) := ⟨fun e => e j, .inl ⟨j,rfl,rfl⟩⟩
def top {k : Nat} : T V (push k γ) k := ix 0
def par (a : V) : T V γ i := ⟨fun _ => a, .inr ⟨a,rfl⟩⟩
def T.up {k : Nat} (a : T V γ i) : T V (push k γ) i where
  val e := a fun j => e (j+1)
  atom := by
    rcases a.atom with ⟨j,h,e⟩|⟨x,e⟩
    · exact .inl ⟨j+1,h,by rw [e]⟩
    · exact .inr ⟨x,by rw [e]⟩

-- Derivations are finite stratified formulas with their interpretation
-- as index. Binders require ONE expression for all bound values.
inductive D (M : V → V → Prop) : Types → (Env V → Prop) → Prop
  | eq {γ : Types} {i : Nat} (x y : T V γ i) : D M γ (fun e => x e = y e)
  | mem {γ : Types} {i : Nat} (x : T V γ i) (y : T V γ (i+1)) : D M γ (fun e => M (x e) (y e))
  | and {γ : Types} {p q : Env V → Prop} : D M γ p → D M γ q → D M γ (fun e => p e ∧ q e)
  | or {γ : Types} {p q : Env V → Prop} : D M γ p → D M γ q → D M γ (fun e => p e ∨ q e)
  | imp {γ : Types} {p q : Env V → Prop} : D M γ p → D M γ q → D M γ (fun e => p e → q e)
  | iff {γ : Types} {p q : Env V → Prop} : D M γ p → D M γ q → D M γ (fun e => p e ↔ q e)
  | neg {γ : Types} {p : Env V → Prop} : D M γ p → D M γ (fun e => ¬ p e)
  | ex {γ : Types} (i : Nat) {p : Env V → Prop} : D M (push i γ) p → D M γ (fun e => ∃ x, p (push x e))
  | all {γ : Types} (i : Nat) {p : Env V → Prop} : D M (push i γ) p → D M γ (fun e => ∀ x, p (push x e))

structure NF (V : Type) where
  mem : V → V → Prop
  ext : ∀ {x y}, (∀ p, mem p x ↔ mem p y) → x=y
  comp : ∀ {γ : Types} {p : Env V → Prop}, D mem γ p →
    ∀ e : Env V, ∃ S, ∀ x, mem x S ↔ p (push x e)

-- A homogeneous definable injection missing a point is the intermediate
-- interface. Infinity.lean constructs it from the pure model using Specker.
structure Shift (N : NF V) where
  z : V
  s : V → V
  inj : ∀ {u v}, s u = s v → u=v
  miss : ∀ x, s x ≠ z
  sd : ∀ {γ : Types} {i : Nat} (x y : T V γ (i+6)),
    D N.mem γ (fun e => s (x e) = y e)

theorem Shift.three {N : NF V} (q : Shift N) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  ⟨q.z,q.s q.z,q.s (q.s q.z), (q.miss _).symm, (q.miss _).symm,
    fun h => (q.miss _) (q.inj h).symm⟩

-- Define the predicate with a distinguished first variable, and instantiate
-- its remaining parameters by constant terms.
abbrev Pred (m : V → V → Prop) (i : Nat) (P : V → Prop) :=
  ∀ {γ : Types} (x : T V γ i), D m γ (fun e => P (x e))
abbrev Rel (m : V → V → Prop) (i : Nat) (R : V → V → Prop) :=
  ∀ {γ : Types} (x y : T V γ i), D m γ (fun e => R (x e) (y e))
theorem collect (N : NF V) (a : V) (i : Nat) (P : V → Prop)
    (d : Pred N.mem i P) : ∃ S, ∀ x, N.mem x S ↔ P x :=
  N.comp (d (γ:=fun _ => i) (ix 0)) (fun _ => a)
end Quine
