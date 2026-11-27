module
public import Champion.K214.Semantic.BusyBeaver.ZFC.KSeed222

/-!
The quantified logic of K214's safe-negative seed.
Source: generalized-safe-seed.txt, lines 74-100. The predicates below are
arbitrary. This module does not assert the named-formula environment adapter,
the repeated-role case, or any numerical-calculus or machine equivalence.
-/

@[expose] public section
namespace K214.SafeSeedLogic

open SetTheory.BusyBeaver.ZFC.KSeed222 (SeedProp)

universe u
variable {V : Type u}

/-- Subset is expressed only through the supplied membership relation. -/
def Subset (mem : V → V → Prop) (x y : V) : Prop :=
  ∀ w, mem w x → mem w y

/-- The negative request at input x and the fixed container C. -/
def NegativeRequest (mem B : V → V → Prop) (C x : V) : Prop :=
  ∀ y, (∀ z, mem z C → B x z) → B x y

/-- The positive request for the complement of B, at the same container. -/
def Request (mem B : V → V → Prop) (C x : V) : Prop :=
  ∀ y, ¬ B x y → ∃ z, ¬ B x z ∧ mem z C

/-- The negative closure clause after normalizing the named environments. -/
def NegativeClosure (mem B : V → V → Prop) (C : V) : Prop :=
  ∀ y, mem y C →
    ¬ ∀ x, (∀ z, Subset mem z y → NegativeRequest mem B C z) → B x y

/-- Every member is an output and all its subsets have their requests met. -/
def Closure (mem B : V → V → Prop) (C : V) : Prop :=
  ∀ y, mem y C → ∃ x, ¬ B x y ∧
    ∀ z, Subset mem z y → Request mem B C z

/-- The entire negative seed, retaining the same C in its two clauses. -/
def NegativeSeed (mem B : V → V → Prop) (A : V) : Prop :=
  ¬ ∀ C, NegativeClosure mem B C → ¬ NegativeRequest mem B C A

/-- The negative request is the positive request for the complement matrix. -/
theorem negativeRequest_iff (mem B : V → V → Prop) (C x : V) :
    NegativeRequest mem B C x ↔ Request mem B C x := by
  classical
  constructor
  · intro h y hy
    apply Classical.byContradiction
    intro hn
    apply hy
    apply h y
    intro z hz
    apply Classical.byContradiction
    intro hnz
    exact hn ⟨z, hnz, hz⟩
  · intro h y hAll
    apply Classical.byContradiction
    intro hy
    obtain ⟨z, hzB, hzC⟩ := h y hy
    exact hzB (hAll z hzC)

/-- The fixed-container negative and positive closure clauses coincide. -/
theorem negativeClosure_iff (mem B : V → V → Prop) (C : V) :
    NegativeClosure mem B C ↔ Closure mem B C := by
  classical
  constructor
  · intro h y hy
    apply Classical.byContradiction
    intro hn
    apply h y hy
    intro x hRequests
    apply Classical.byContradiction
    intro hx
    apply hn
    refine ⟨x, hx, ?_⟩
    intro z hz
    exact (negativeRequest_iff mem B C z).mp (hRequests z hz)
  · intro h y hy hAll
    obtain ⟨x, hx, hRequests⟩ := h y hy
    apply hx
    apply hAll x
    intro z hz
    exact (negativeRequest_iff mem B C z).mpr (hRequests z hz)

/-- The negative seed is exactly the existing positive SeedProp, with one C. -/
theorem negativeSeed_iff_seedProp (mem B : V → V → Prop) (A : V) :
    NegativeSeed mem B A ↔ SeedProp mem (fun x y => ¬ B x y) A := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro C hClosure hRequest
    apply hn
    refine ⟨C, (negativeRequest_iff mem B C A).mp hRequest, ?_⟩
    exact (negativeClosure_iff mem B C).mp hClosure
  · rintro ⟨C, hRequest, hClosure⟩ h
    exact h C ((negativeClosure_iff mem B C).mpr hClosure)
      ((negativeRequest_iff mem B C A).mpr hRequest)

end K214.SafeSeedLogic
