module

public import FactorDef

/-! Elementary identities from the six Peano equations and first-order induction. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Factor

variable {A : Arith} [m : Laws A]
include m

theorem nz (x : V A) : S x ≠ 0 := m.pa.nz _
theorem inj {x y : V A} (h : S x = S y) : x = y := m.pa.inj h
theorem add0 (x : V A) : x + 0 = x := m.pa.add0 _
theorem addS (x y : V A) : x + S y = S (x+y) := m.pa.addS _ _
theorem mul0 (x : V A) : x * 0 = 0 := m.pa.mul0 _
theorem mulS (x y : V A) : x * S y = x*y + x := m.pa.mulS _ _

theorem casesV (x : V A) : x = 0 ∨ ∃ y, x = S y := by
  refine ind (P := fun u => u = 0 ∨ ∃ y, u = S y) ?_ (.inl rfl) (fun u _ => .inr ⟨u,rfl⟩) x
  apply DF.or (DT.top.eq (.const 0))
  apply DF.ex
  exact DT.top.up.eq DT.top.succ

theorem add1 (x : V A) : x + 1 = S x := by
  change x + S 0 = S x
  rw [addS,add0]

theorem zero_add (x : V A) : 0 + x = x := by
  refine ind (P := fun u => 0 + u = u) ?_ (add0 _) ?_ x
  · exact ((DT.const 0).add .top).eq .top
  intro u h; rw [addS,h]

theorem S_add (x y : V A) : S x + y = S (x+y) := by
  refine ind (P := fun u => S x + u = S (x+u)) ?_ ?_ ?_ y
  · exact ((DT.const (S x)).add .top).eq (((DT.const x).add .top).succ)
  · rw [add0,add0]
  intro u h; rw [addS,h,addS]

theorem plus_assoc (x y z : V A) : (x+y)+z = x+(y+z) := by
  refine ind (P := fun u => (x+y)+u = x+(y+u)) ?_ ?_ ?_ z
  · exact ((DT.const (x+y)).add .top).eq ((DT.const x).add ((DT.const y).add .top))
  · rw [add0,add0]
  intro u h; rw [addS,addS,addS,h]

theorem plus_comm (x y : V A) : x+y = y+x := by
  refine ind (P := fun u => x+u = u+x) ?_ ?_ ?_ y
  · exact ((DT.const x).add .top).eq (DT.top.add (.const x))
  · rw [add0,zero_add]
  intro u h; rw [addS,S_add,h]

instance : Std.Associative (α := V A) (· + ·) := ⟨plus_assoc⟩
instance : Std.Commutative (α := V A) (· + ·) := ⟨plus_comm⟩

theorem cancelR (x y z : V A) : x+z = y+z → x = y := by
  refine ind (P := fun u => x+u = y+u → x = y) ?_ ?_ ?_ z
  · exact (((DT.const x).add .top).eq ((DT.const y).add .top)).imp ((DT.const x).eq (.const y))
  · rw [add0,add0]; exact fun h => h
  intro u ih h; rw [addS,addS] at h; exact ih (inj h)

theorem cancelL {x y z : V A} (h : z+x = z+y) : x = y := by
  rw [plus_comm z x,plus_comm z y] at h; exact cancelR _ _ _ h

theorem neq_sum (x y : V A) : x + S y ≠ x := by
  intro e
  exact nz y (cancelL (e.trans (add0 x).symm))

theorem zero_mul (x : V A) : 0*x = 0 := by
  refine ind (P := fun u => 0*u = 0) ?_ (mul0 _) ?_ x
  · exact ((DT.const 0).mul .top).eq (.const 0)
  intro u h; rw [mulS,add0,h]

theorem S_mul (x y : V A) : S x*y = x*y+y := by
  refine ind (P := fun u => S x*u = x*u+u) ?_ ?_ ?_ y
  · exact ((DT.const (S x)).mul .top).eq (((DT.const x).mul .top).add .top)
  · rw [mul0,mul0,add0]
  intro u ih
  rw [mulS,ih,mulS,← add1 x,← add1 u]
  ac_rfl

theorem times_comm (x y : V A) : x*y = y*x := by
  refine ind (P := fun u => x*u = u*x) ?_ ?_ ?_ y
  · exact ((DT.const x).mul .top).eq (DT.top.mul (.const x))
  · rw [mul0,zero_mul]
  intro u h; rw [mulS,S_mul,h]

theorem mul_add (x y z : V A) : x*(y+z) = x*y+x*z := by
  refine ind (P := fun u => x*(y+u) = x*y+x*u) ?_ ?_ ?_ z
  · exact ((DT.const x).mul ((DT.const y).add .top)).eq
      ((DT.const (x*y)).add ((DT.const x).mul .top))
  · rw [add0,mul0,add0]
  intro u h; rw [addS,mulS,h,mulS,plus_assoc]

theorem add_mul (x y z : V A) : (x+y)*z = x*z+y*z := by
  rw [times_comm,mul_add,times_comm z x,times_comm z y]

theorem times_assoc (x y z : V A) : (x*y)*z = x*(y*z) := by
  refine ind (P := fun u => (x*y)*u = x*(y*u)) ?_ ?_ ?_ z
  · exact ((DT.const (x*y)).mul .top).eq ((DT.const x).mul ((DT.const y).mul .top))
  · rw [mul0,mul0,mul0]
  intro u h; rw [mulS,h,mulS,mul_add]

instance : Std.Associative (α := V A) (· * ·) := ⟨times_assoc⟩
instance : Std.Commutative (α := V A) (· * ·) := ⟨times_comm⟩

theorem mul1 (x : V A) : x*1 = x := by
  change x*S 0 = x; rw [mulS,mul0,zero_add]

theorem one_mul (x : V A) : 1*x = x := by rw [times_comm,mul1]

theorem pos_mul {x y : V A} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  obtain ⟨a,rfl⟩ := (casesV x).resolve_left hx
  obtain ⟨b,rfl⟩ := (casesV y).resolve_left hy
  rw [mulS,addS]; exact nz _

#print axioms plus_assoc
#print axioms times_assoc
#print axioms pos_mul
end ConjectureMachines.Zf173.Logic.PAInterp.Factor
