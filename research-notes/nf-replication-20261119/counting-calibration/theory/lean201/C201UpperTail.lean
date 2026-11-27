module
public import C201GroundChart

@[expose] public section

/-! Kernel verification of the countable-chain splice employed in the upper
model construction. The set-theoretic production of the represented chain,
its old-to-new label permutation, and this particular represented function
are the separate NF+AxCount argument in ../theorem.md. No axiom of external
function-space surjectivity is assumed. -/
namespace NF201.Upper
universe u v
variable {D : Type u}

structure Basis (D : Type u) where
  app : D → D → D
  K : D → D
  B : D
  k_app : ∀ x y, app (K x) y = x
  b_app : ∀ x y z, app (app (app B x) y) z = app (app x (K z)) (app y z)
  ext : ∀ {x y}, (∀ z, app x z = app y z) → x = y

structure Tail (S : Basis D) (N : Type v) where
  zero : N
  succ : N → N
  q : D
  j : D
  a : N → D
  head : D
  head_val : head = S.K S.B
  -- The a-labels form the allocated K-chain, starting with the old F code.
  a_succ : ∀ n, a (succ n) = S.K (a n)
  -- Representation of J at the finite prefix of its designated chain.
  step0 : S.app j head = S.K head
  step1 : S.app j (S.K head) = S.K (S.K head)
  step2 : S.app j (S.K (S.K head)) = S.K (S.K (S.K head))
  bridge : S.app j (S.K (S.K (S.K head))) = a zero
  a_step : ∀ n, S.app j (a n) = a (succ n)
  -- A nonexceptional point returns the common default, with q among them.
  defaultRow : ∀ x, x ≠ head → x ≠ S.K head → x ≠ S.K (S.K head) →
    x ≠ S.K (S.K (S.K head)) → (∀ n, x ≠ a n) → S.app j x = head
  jq : S.app j q = head
  -- This last scalar evaluation is the unique boundary condition; the
  -- theorem below derives it directly from the three reads in the old F.
  a0q : S.app (a zero) q = S.K (S.K (S.K head))
  tru : ∀ f x, S.app f x = x → S.app (S.app q f) x = S.K j
  fal : ∀ f x, S.app f x ≠ x → S.app (S.app q f) x = j
  distinct : S.K j ≠ j

namespace Tail
variable {S : Basis D} {N : Type v} (C : Tail S N)
local infixl:75 " ⬝ " => S.app

def member (x : D) : Prop :=
  x=C.head ∨ x=S.K C.head ∨ x=S.K (S.K C.head) ∨
  x=S.K (S.K (S.K C.head)) ∨ ∃ n, x=C.a n

theorem in_range (x : D) : C.member (C.j ⬝ x) := by
  classical
  by_cases h₀ : x=C.head
  · exact Or.inr (Or.inl (h₀ ▸ C.step0))
  by_cases h₁ : x=S.K C.head
  · exact Or.inr (Or.inr (Or.inl (h₁ ▸ C.step1)))
  by_cases h₂ : x=S.K (S.K C.head)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h₂ ▸ C.step2))))
  by_cases h₃ : x=S.K (S.K (S.K C.head))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨C.zero,h₃ ▸ C.bridge⟩)))
  by_cases ha : ∃ n, x=C.a n
  · obtain ⟨n,h⟩ := ha
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨C.succ n,h ▸ C.a_step n⟩)))
  exact Or.inl (C.defaultRow x h₀ h₁ h₂ h₃ (fun n e => ha ⟨n,e⟩))

theorem read (x : D) (hx : C.member x) : (C.j ⬝ x) ⬝ C.q = x := by
  obtain h | h | h | h | ⟨n,h⟩ := hx
  · rw [h,C.step0,S.k_app]
  · rw [h,C.step1,S.k_app]
  · rw [h,C.step2,S.k_app]
  · rw [h,C.bridge,C.a0q]
  · rw [h,C.a_step,C.a_succ,S.k_app]

def toChart : NF201.GroundChart.Chart D where
  app := S.app
  K := S.K
  J := C.j
  B := S.B
  q := C.q
  b_eq := by rw [C.jq,C.head_val,S.k_app]
  k_app := S.k_app
  b_app := S.b_app
  ext := S.ext
  q_true := C.tru
  q_false := C.fal
  scalar := fun x => C.read (C.j ⬝ x) (C.in_range x)
  distinct := C.distinct
end Tail

/-- All old and new applications needed at the unique cut between finite
prefix and infinite tail. Intermediate old rows involved are unchanged:
the labels q, KJ and J. The represented F code a₀ itself is preserved. -/
theorem three_read_bridge (S : Basis D) (old : D → D → D) (K₀ : D → D)
    (a₀ q f g j v : D)
    (hF : S.app a₀ q = K₀ (K₀ (K₀ (old (old (old q f) g) f))))
    (hq : old q f = S.K j) (hk : old (S.K j) g = j) (hj : old j f = v)
    (hK : K₀ (K₀ (K₀ v)) = S.K (S.K (S.K v))) :
    S.app a₀ q = S.K (S.K (S.K v)) := by
  rw [hF,hq,hk,hj,hK]
end NF201.Upper

#print axioms NF201.Upper.Tail.toChart
#print axioms NF201.Upper.three_read_bridge
