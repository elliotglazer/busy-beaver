module

public import FactorFrame

/-!
# A literal first-order arithmetic formula for each native code

Five names are local to an atomic membership test. The remaining names are
a uniform shift of the native labels. Implication and generalization are
preserved literally by the translation.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Factor

def conj (p q : Formula) : Formula := .imp (.imp p (.imp q .bot)) .bot
def existsAt (i : Nat) (p : Formula) : Formula := .imp (.all i (.imp p .bot)) .bot

variable {A : Arith}

theorem sat_conj (ρ : Nat → V A) (p q : Formula) :
    (conj p q).sat A ρ ↔ p.sat A ρ ∧ q.sat A ρ := by
  change (¬(p.sat A ρ → ¬ q.sat A ρ)) ↔ _
  exact ⟨fun h => ⟨Classical.byContradiction (fun n => h (fun e => (n e).elim)),
    Classical.byContradiction (fun n => h (fun _ => n))⟩,fun h f => f h.1 h.2⟩

theorem sat_existsAt (ρ : Nat → V A) (i : Nat) (p : Formula) :
    (existsAt i p).sat A ρ ↔ ∃ x : V A, p.sat A (upd ρ i x) := by
  change (¬∀ x : V A, ¬p.sat A (upd ρ i x)) ↔ _
  exact ⟨fun h => Classical.byContradiction (fun n => h (fun a ha => n ⟨a,ha⟩)),
    fun ⟨a,ha⟩ f => f a ha⟩

def epack (x y : Expr) : Expr := .add (.mul (.add x y) (.add x y)) x

def efactor (b i : Expr) : Expr := .succ (.mul (.succ i) b)

theorem eval_epack (ρ : Nat → V A) (x y : Expr) :
    (epack x y).eval A ρ = pack (A := A) (x.eval A ρ) (y.eval A ρ) := rfl

theorem eval_efactor (ρ : Nat → V A) (b i : Expr) :
    (efactor b i).eval A ρ = factor (A := A) (b.eval A ρ) (i.eval A ρ) := rfl

def memAt (i z : Nat) : Formula :=
  existsAt 0 (existsAt 1 (existsAt 2 (existsAt 3 (existsAt 4
    (conj (.eq (.var (z+5)) (epack (.var 0) (epack (.var 1) (.var 2))))
      (conj (.eq (.var 0) (.add (.var (i+5)) (.succ (.var 3))))
        (.eq (.var 2) (.mul (efactor (.var 1) (.var (i+5))) (.var 4)))))))))

theorem sat_memAt (ρ : Nat → V A) (i z : Nat) :
    (memAt i z).sat A ρ ↔ member (A := A) (ρ (i+5)) (ρ (z+5)) := by
  unfold memAt
  simp only [sat_existsAt,sat_conj,Formula.sat,eval_epack,eval_efactor,Expr.eval,upd]
  simp only [ite_true,ite_false,show ∀ j : Nat, j+5 ≠ 0 by omega,
    show ∀ j : Nat, j+5 ≠ 1 by omega,show ∀ j : Nat, j+5 ≠ 2 by omega,
    show ∀ j : Nat, j+5 ≠ 3 by omega,show ∀ j : Nat, j+5 ≠ 4 by omega]
  constructor
  · rintro ⟨L,b,w,r,s,e,h,k⟩
    exact ⟨L,b,w,e,⟨r,h⟩,⟨s,k⟩⟩
  rintro ⟨L,b,w,e,⟨r,h⟩,⟨s,k⟩⟩
  exact ⟨L,b,w,r,s,e,h,k⟩

def formal : FOFormula → Formula
  | .bot => .bot
  | .eq x y => .eq (.var (x+5)) (.var (y+5))
  | .mem x y => memAt x y
  | .imp p q => .imp (formal p) (formal q)
  | .all x p => .all (x+5) (formal p)

def tail (ρ : Nat → V A) (i : Nat) := ρ (i+5)

theorem tail_upd (ρ : Nat → V A) (x : Nat) (a : V A) :
    tail (A := A) (upd ρ (x+5) a) = upd (tail (A := A) ρ) x a := by
  funext i; simp [tail,upd]

theorem sat_formal (ρ : Nat → V A) (φ : FOFormula) :
    (formal φ).sat A ρ ↔ (frame A).sat (tail (A := A) ρ) φ := by
  induction φ generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem i j => exact sat_memAt (A := A) ρ i j
  | imp _ _ ih ik => exact imp_congr (ih ρ) (ik ρ)
  | all x φ ih =>
    rw [formal,Formula.sat,Frame.sat]
    refine forall_congr' (fun a => ?_)
    rw [ih,tail_upd]

def arithCode (c : Nat) := formal (Native.read c)

theorem arithCode_I (a b : Nat) :
    arithCode (cI a b) = .imp (arithCode a) (arithCode b) := by
  simp only [arithCode,Native.read_I,formal]

theorem arithCode_Q (a b : Nat) :
    arithCode (cQ a b) = .all (a+5) (arithCode b) := by
  simp only [arithCode,Native.read_Q,formal]

theorem arithCode_F : arithCode 1 = .bot := by rw [arithCode,Native.read_one,formal]

theorem arithCode_valid (h : Peano A) {c : Nat} (d : CGB2Proof c) (ρ : Nat → A.U) :
    (arithCode c).sat A ρ :=
  (sat_formal (A := A) ρ _).mpr (native_valid h d _)

#print axioms sat_memAt
#print axioms sat_formal
#print axioms arithCode_valid
end ConjectureMachines.Zf173.Logic.PAInterp.Factor
