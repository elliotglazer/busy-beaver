import Calibrate145
import Build145
import GateChain145

namespace Rising145
open NF188.Relabel Rising VariableMarker Pass147.Calibration
variable {V : Type} {s : Sig V}

/-- Retain the application, constant operation and abstractor of the signature. -/
def basis (e : Laws s Eq) : Basis V where
  app := s.f
  K := s.k
  B := s.b
  k_app := e.k
  b_app u v x := e.b x u v
  ext := Rising.extensional e

/-- The normalized tester is a term in the original basis with parameters W and C. -/
noncomputable def calibrate (A : Basis V) (W C : V)
    (off : ∀ x y : V, x ≠ y → diag A W x y = C)
    (on : ∀ x : V, diag A W x x ≠ C) : Forward.Ops V where
  toBasis := A
  test := norm A W C
  yes := C
  no := diag A W C C
  ne := (on C).symm
  eqTrue x y := (equality A W C off on x y).1
  eqFalse x y := (equality A W C off on x y).2

namespace Stage
variable (w : Stage s) (z : ∀ a b, Split s w.rel a b)

/-- Take the tester provided by the total, separated quotient. -/
noncomputable def ops : Forward.Ops w.cong.Space :=
  let t := w.cong.model w.laws
  let a := eye t
  let f := w.cong.calibrated w.laws w.sep z
  calibrate (basis (w.cong.pass w.laws)) (W t a (K t a)) (T t a a) f.1 f.2

theorem preserved :
    (w.ops z).toBasis = basis (w.cong.pass w.laws) ∧
    (∀ x y, (w.ops z).app (w.cong.inj x) (w.cong.inj y) = w.cong.inj (s.f x y)) ∧
    (∀ x, (w.ops z).K (w.cong.inj x) = w.cong.inj (s.k x)) ∧
    (w.ops z).B = w.cong.inj s.b :=
  ⟨rfl,fun _ _ => rfl,fun _ => rfl,rfl⟩
#print axioms ops
#print axioms preserved
end Stage
end Rising145
