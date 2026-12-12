import Turing.Calculus.RelationEquations.Meredith

/- The B3 replacement, independent of representation or the other bundle factors. -/
namespace I3Audit
open Turing.Calculus.RelationEquations

structure Algebra (A : Type) where
  N : A → A → A
  p : A → A → A
  n : A → A
  C : A → A
  E : A
  I : A
  J : A

namespace Algebra
variable {A : Type} (M : Algebra A)
def m (x y : A) := M.n (M.N x y)
def U := M.N (M.n M.E) M.E
def b2 (a b c : A) := M.N (M.p (M.C a) (M.m (M.n (M.p a b)) c)) b
def old3 (d : A) := M.N (M.p d M.J) (M.p M.J (M.n d))
def new3 (d : A) := M.N (M.p (M.C M.J) (M.p d M.J)) (M.n d)

variable (h : MeredithLaws M.m M.n)

include h in
theorem nm (a b : A) : M.n (M.m a b) = M.N a b := h.involution _

include h in
theorem ns (a b : A) : M.N a b = M.N b a := by
  rw [← M.nm h a b, ← M.nm h b a, h.commutative a b]

include h in
theorem bot (a b : A) : M.m (M.m (M.n a) a) b = M.m (M.n a) a := by
  have g := h.absorption (M.n a) (M.n b)
  rw [h.involution a] at g
  have f := h.complement_meet a (M.n b)
  rw [h.involution b, h.commutative b a] at f
  rw [h.associative, ← f, ← h.associative, g]

include h in
theorem nt (a : A) : M.N (M.n a) a = M.U := by
  have eq : M.m (M.n a) a = M.m (M.n M.E) M.E := by
    calc
      _ = M.m (M.m (M.n a) a) (M.m (M.n M.E) M.E) := (M.bot h _ _).symm
      _ = _ := (h.commutative _ _).trans (M.bot h _ _)
  rw [U, ← M.nm h, ← M.nm h (M.n M.E), eq]

include h in
theorem top (a : A) : M.m M.U a = a := by
  rw [h.commutative, ← M.nt h a, ← M.nm h]
  exact h.absorption _ _

include h in
theorem split (a b : A) : M.m a b = M.U ↔ a = M.U ∧ b = M.U := by
  constructor
  · intro eq
    constructor
    · calc
        a = M.m M.U a := (M.top h _).symm
        _ = M.m a b := by rw [← eq, h.associative, h.commutative b a,
          ← h.associative, h.idempotent]
        _ = M.U := eq
    · calc
        b = M.m M.U b := (M.top h _).symm
        _ = M.m a b := by rw [← eq, h.associative, h.idempotent]
        _ = M.U := eq
  · rintro ⟨rfl,rfl⟩
    exact h.idempotent _

include h in
theorem orth {x y : A} (e : M.N x y = M.U) : M.m (M.n x) y = y := by
  rw [← h.complement_meet y x, M.nm h, M.ns h y x, e, M.top h]

variable (nandC : ∀ a b, M.N (M.C a) (M.C b) = M.C (M.N a b))
         (idR : ∀ a, M.p a M.I = a)
         (B2 : ∀ a b c, M.b2 a b c = M.U)

include h nandC in
theorem cn (a : A) : M.C (M.n a) = M.n (M.C a) := by
  have f (x : A) : M.N x x = M.n x := by rw [← M.nm h, h.idempotent]
  rw [← f a, ← nandC, f]

include h B2 in
theorem rot (a b z : A) (e : M.N (M.p a b) z = M.U) :
    M.N (M.p (M.C a) z) b = M.U := by
  have g := B2 a b z
  unfold b2 at g
  rwa [M.orth h e] at g

include h B2 idR in
theorem twice (a : A) : M.N (M.p (M.C (M.C a)) M.I) (M.n a) = M.U := by
  apply M.rot h B2
  apply M.rot h B2
  rw [idR, M.ns h, M.nt h]

include h B2 idR nandC in
theorem cc (a : A) : M.C (M.C a) = a := by
  have f := M.twice h idR B2 a
  rw [idR, M.ns h] at f
  have g := M.twice h idR B2 (M.n a)
  rw [idR, h.involution, M.cn h nandC a, M.cn h nandC (M.C a)] at g
  have l := M.orth h f
  have r := M.orth h g
  rw [h.involution, h.commutative] at l
  rw [h.involution] at r
  exact l.symm.trans r

include h B2 idR nandC in
theorem preservation (d : A) : M.old3 d = M.U ↔ M.new3 d = M.U := by
  unfold old3 new3
  rw [M.ns h (M.p d M.J)]
  constructor
  · exact M.rot h B2 M.J (M.n d) (M.p d M.J)
  · intro hyp
    have result := M.rot h B2 (M.C M.J) (M.p d M.J) (M.n d) hyp
    rwa [M.cc h nandC idR B2] at result

def bundle (x y z u v w : A) := M.m x (M.m y (M.m z (M.m u (M.m v w))))

/-- Each word gives a single quadruple. Only the ordinary triple must be onto.
    The other four factors may depend on the whole word. The equation numbers
    refer to the order in Appendix A of the 276-state paper. -/
theorem packed_iff {W : Type} (a b c d : W → A)
    (onto : ∀ x y z : A, ∃ w, a w = x ∧ b w = y ∧ c w = z)
    (f₁ f₄ f₅ f₆ : W → A)
    (eq1 : ∀ w, M.N (M.C (a w)) (M.C (b w)) = M.C (M.N (a w) (b w)))
    (eq2 : ∀ w, M.p (a w) M.I = a w)
    (eq5 : ∀ w, a w = M.m (M.n (M.n (M.N (M.n (a w)) (b w)))) (a w))
    (eq8 : ∀ w, M.m (b w) (M.m (c w) (a w)) =
      M.m (M.n (M.n (M.N (M.n (a w)) (b w)))) (M.m (c w) (b w))) :
    (∀ w, M.bundle (f₁ w) (M.b2 (a w) (b w) (c w)) (M.old3 (d w))
          (f₄ w) (f₅ w) (f₆ w) = M.U) ↔
    (∀ w, M.bundle (f₁ w) (M.b2 (a w) (b w) (c w)) (M.new3 (d w))
          (f₄ w) (f₅ w) (f₆ w) = M.U) := by
  have laws : MeredithLaws M.m M.n := by
    apply meredithLaws
    · intro x y
      obtain ⟨w, hx, hy, _⟩ := onto x y x
      rw [← hx, ← hy]
      exact (eq5 w).symm
    · intro x y z
      obtain ⟨w, hx, hy, hz⟩ := onto x y z
      rw [← hx, ← hy, ← hz]
      exact (eq8 w).symm
  have conv : ∀ x y, M.N (M.C x) (M.C y) = M.C (M.N x y) := by
    intro x y
    obtain ⟨w, hx, hy, _⟩ := onto x y x
    rw [← hx, ← hy]
    exact eq1 w
  have identity : ∀ x, M.p x M.I = x := by
    intro x
    obtain ⟨w, hx, _⟩ := onto x x x
    rw [← hx]
    exact eq2 w
  have recover (f : A → A)
      (sat : ∀ w, M.bundle (f₁ w) (M.b2 (a w) (b w) (c w)) (f (d w))
          (f₄ w) (f₅ w) (f₆ w) = M.U) (x y z : A) : M.b2 x y z = M.U := by
    obtain ⟨w, hx, hy, hz⟩ := onto x y z
    rw [← hx, ← hy, ← hz]
    exact ((M.split laws _ _).mp ((M.split laws _ _).mp (sat w)).2).1
  have replace (f g : A → A)
      (sat : ∀ w, M.bundle (f₁ w) (M.b2 (a w) (b w) (c w)) (f (d w))
          (f₄ w) (f₅ w) (f₆ w) = M.U)
      (imp : ∀ x, f x = M.U → g x = M.U) (w : W) :
      M.bundle (f₁ w) (M.b2 (a w) (b w) (c w)) (g (d w))
          (f₄ w) (f₅ w) (f₆ w) = M.U := by
    obtain ⟨one, rest⟩ := (M.split laws _ _).mp (sat w)
    obtain ⟨two, tail⟩ := (M.split laws _ _).mp rest
    obtain ⟨three, last⟩ := (M.split laws _ _).mp tail
    exact (M.split laws _ _).mpr ⟨one, (M.split laws _ _).mpr
      ⟨two, (M.split laws _ _).mpr ⟨imp _ three, last⟩⟩⟩
  constructor
  · intro sat
    exact replace M.old3 M.new3 sat fun x =>
      (M.preservation laws conv identity (recover M.old3 sat) x).mp
  · intro sat
    exact replace M.new3 M.old3 sat fun x =>
      (M.preservation laws conv identity (recover M.new3 sat) x).mpr

end Algebra
end I3Audit
