/-
  Local formal check of the maximal consistent theories for the 187-token system.
  The four combinator derivations adapt the public CGB2Core.lean formulas.
  Original formulas Copyright (c) 2026 Google LLC, Apache 2.0.
-/
import CMarker
namespace ChimeCmd.Canon
set_option maxHeartbeats 1500000
abbrev Th := Proof raw

theorem idP (x : Nat) : Th (I x x) :=
  .mp (Proof.mp (rawHilbert.swA_cB' x (I 0 x) x)
    (.mp (rawHilbert.swA_luk29 0 x) .zero)) (rawHilbert.swA_cK x 0)

theorem comp {x y z : Nat} (p : Th (I x y)) (q : Th (I y z)) : Th (I x z) :=
  rawHilbert.swA_cComp p q

theorem swap (a b c : Nat) : Th (I (I a (I b c)) (I b (I a c))) :=
  comp (rawHilbert.swA_cB a (I b c) c)
    (.mp (rawHilbert.swA_cB b (I (I b c) c) (I a c)) (rawHilbert.swA_luk29 b c))

theorem pierce (x y : Nat) : Th (I (I (I x y) x) x) := by
  have p : Th (I (I (I x y) x) (I 0 x)) :=
    .mp (.mp (swap (I (I x y) x) (I x x) (I 0 x)) (rawA7 x x 0 y)) (idP x)
  exact rawHilbert.swA_cComp p (.mp (rawHilbert.swA_luk29 0 x) .zero)

theorem contr (a b : Nat) : Th (I (I a (I a b)) (I a b)) :=
  comp (.mp (rawHilbert.swA_cB (I (I a b) a) a (I a b)) (pierce a b)) (pierce (I a b) a)

theorem dist (a b c : Nat) : Th (I (I a (I b c)) (I (I a b) (I a c))) :=
  comp
    (.mp (rawHilbert.swA_cB' a (I b c) (I (I a b) (I a c))) (rawHilbert.swA_cB' a b c))
    (comp (swap a (I a b) (I a c))
      (.mp (rawHilbert.swA_cB' (I a b) (I a (I a c)) (I a c)) (contr a c)))

abbrev SetN := Nat → Prop
def add (g : SetN) (x : Nat) := fun n => n=x ∨ g n
inductive Ded (g : SetN) : Nat → Prop where
  | ax {p} : Th p → Ded g p
  | localP {p} : g p → Ded g p
  | mp {p q} : Ded g (I p q) → Ded g p → Ded g q
variable {g j : SetN} {p q : Nat}

theorem Ded.mono (h : Ded g p) (inc : ∀ a, g a → j a) : Ded j p := by
  induction h with
  | ax h => exact .ax h
  | localP h => exact .localP (inc _ h)
  | mp _ _ h k => exact .mp h k

theorem deduct (d : Ded (add g p) q) : Ded g (I p q) := by
  induction d with
  | @ax a h => exact .ax (.mp (rawHilbert.swA_cK a p) h)
  | @localP a h =>
    rcases h with e|h
    · subst a; exact .ax (idP p)
    · exact .mp (.ax (rawHilbert.swA_cK a p)) (.localP h)
  | @mp a b _ _ h k => exact .mp (.mp (.ax (dist p a b)) h) k

def Cons (g : SetN) := ¬Ded g (D 0)
def seq (g : SetN) : Nat → SetN
  | 0 => g
  | k+1 => fun a => seq g k a ∨ (a=k ∧ ¬Ded (seq g k) (N 0 k))

theorem inc {m n : Nat} (h : m ≤ n) : ∀ a, seq g m a → seq g n a := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih =>
    intro a ha
    rw [seq]
    exact Or.inl (ih _ ha)

theorem consSeq (c : Cons g) (k : Nat) : Cons (seq g k) := by
  induction k with
  | zero => exact c
  | succ k ih =>
    intro bad
    by_cases h : Ded (seq g k) (N 0 k)
    · apply ih
      refine bad.mono ?_
      intro x a
      rw [seq] at a
      exact a.elim id fun t => False.elim (t.2 h)
    · apply h
      apply deduct
      refine bad.mono ?_
      intro x a
      rw [seq] at a
      exact a.elim Or.inr (fun t => Or.inl t.1)

structure World where
  has : Nat → Prop
  th : ∀ {p}, Th p → has p
  mp : ∀ {p q}, has (I p q) → has p → has q
  con : ¬has (D 0)
  full : ∀ p, ¬has p → has (N 0 p)

def extend (c : Cons g) : World where
  has p := ∃ k, Ded (seq g k) p
  th h := ⟨0,.ax h⟩
  mp := by
    rintro p q ⟨m,a⟩ ⟨n,b⟩
    exact ⟨max m n,.mp (a.mono (inc (Nat.le_max_left ..))) (b.mono (inc (Nat.le_max_right ..)))⟩
  con := by rintro ⟨k,h⟩; exact consSeq c k h
  full := by
    intro p hp
    by_cases h : Ded (seq g p) (N 0 p)
    · exact ⟨p,h⟩
    · exfalso
      apply hp
      exact ⟨p+1,.localP (by rw [seq]; exact Or.inr ⟨rfl,h⟩)⟩

theorem includeBase (c : Cons g) (h : g p) : (extend c).has p := ⟨0,.localP h⟩

theorem imp (w : World) (a b : Nat) : w.has (I a b) ↔ (w.has a → w.has b) := by
  refine ⟨fun h => w.mp h,?_⟩
  intro h
  by_cases p : w.has a
  · exact w.mp (w.th (rawHilbert.swA_cK b a)) (h p)
  · exact w.mp (w.mp (w.th (rawHilbert.swA_cB a (D 0) b)) (w.full a p)) (w.th (explode 0 b))

theorem bot (w : World) (i : Nat) : w.has (D i) ↔ False :=
  ⟨fun h => w.con (w.mp (w.th (explode i (D 0))) h), False.elim⟩
theorem neg (w : World) (i p : Nat) : w.has (N i p) ↔ ¬w.has p := by
  rw [N,imp,bot]

theorem dne (p : Nat) : Th (I (N 0 (N 0 p)) p) :=
  comp (.mp (rawHilbert.swA_cB' (N 0 p) (D 0) p) (explode 0 p)) (pierce p (D 0))

theorem falsify (h : ¬Ded g p) : ∃ w : World, (∀ q, g q → w.has q) ∧ ¬w.has p := by
  have c : Cons (add g (N 0 p)) := fun b => h (.mp (.ax (dne p)) (deduct b))
  refine ⟨extend c,fun _ k => includeBase c (.inr k),?_⟩
  exact (neg _ 0 p).mp (includeBase c (.inl rfl))

theorem valid (h : ∀ w : World, w.has p) : Th p := by
  apply Classical.byContradiction
  intro b
  have t : ¬Ded (fun _ => False) p := by
    intro e
    apply b
    clear h b
    induction e with
    | ax a => exact a
    | localP a => exact False.elim a
    | mp _ _ a x => exact .mp a x
  obtain ⟨w,_,k⟩ := falsify t
  exact k (h w)

#print axioms extend
#print axioms valid
end ChimeCmd.Canon
