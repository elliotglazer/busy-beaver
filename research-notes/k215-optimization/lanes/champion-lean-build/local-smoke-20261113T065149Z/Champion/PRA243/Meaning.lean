module
public import M6.Zip

@[expose] public section
namespace PRA243
namespace StandardPRA
set_option autoImplicit false
universe u

def fzero {n : Nat} : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

/-- A nondependent case split on a finite index, with no extensionality axiom. -/
def finCase {n : Nat} {α : Sort u} (zero : α) (succ : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => zero
  | ⟨k + 1, h⟩ => succ ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Finite primitive-recursive descriptions. The recursion index is first. -/
inductive Function : Nat → Type where
  | zero (n : Nat) : Function n
  | succ : Function 1
  | proj {n : Nat} (i : Fin n) : Function n
  | comp {n m : Nat} (g : Function (m + 1))
      (fs : Fin (m + 1) → Function n) : Function n
  | primRec {n : Nat} (g : Function n) (h : Function (n + 2)) : Function (n + 1)

inductive Term (n : Nat) : Type where
  | var (i : Fin n) : Term n
  | app {k : Nat} (f : Function k) (args : Fin k → Term n) : Term n

namespace Term

def rename {n m : Nat} (ρ : Fin n → Fin m) : Term n → Term m
  | .var i => .var (ρ i)
  | .app f ts => .app f (fun i => rename ρ (ts i))

def subst {n m : Nat} (σ : Fin n → Term m) : Term n → Term m
  | .var i => σ i
  | .app f ts => .app f (fun i => subst σ (ts i))

def zero {n : Nat} : Term n := .app (.zero 0) Fin.elim0

def succ {n : Nat} (t : Term n) : Term n := .app .succ (fun _ => t)

def liftSubst {n m : Nat} (σ : Fin n → Term m) : Fin (n + 1) → Term (m + 1) :=
  finCase (.var fzero) (fun i => rename Fin.succ (σ i))

end Term

inductive Formula : Nat → Type where
  | falsum {n : Nat} : Formula n
  | equal {n : Nat} (t u : Term n) : Formula n
  | imp {n : Nat} (A B : Formula n) : Formula n
  | all {n : Nat} (A : Formula (n + 1)) : Formula n

namespace Formula

def rename {n m : Nat} (ρ : Fin n → Fin m) : Formula n → Formula m
  | .falsum => .falsum
  | .equal t u => .equal (t.rename ρ) (u.rename ρ)
  | .imp A B => .imp (rename ρ A) (rename ρ B)
  | .all A => .all (rename (finCase fzero (fun i => (ρ i).succ)) A)

def subst {n m : Nat} (σ : Fin n → Term m) : Formula n → Formula m
  | .falsum => .falsum
  | .equal t u => .equal (t.subst σ) (u.subst σ)
  | .imp A B => .imp (subst σ A) (subst σ B)
  | .all A => .all (subst (Term.liftSubst σ) A)

def neg {n : Nat} (A : Formula n) : Formula n := .imp A .falsum

def conj {n : Nat} (A B : Formula n) : Formula n := neg (.imp A (neg B))

def quantifierFree : {n : Nat} → Formula n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .imp A B => quantifierFree A ∧ quantifierFree B
  | _, .all _ => False

def close : {n : Nat} → Formula n → Formula 0
  | 0, A => A
  | _ + 1, A => close (.all A)

def instantiate {n : Nat} (A : Formula (n + 1)) (t : Term n) : Formula n :=
  subst (finCase t Term.var) A

/-- Propositional evaluation treats equations and quantified formulas as atoms. -/
def propEval {n : Nat} (v : Formula n → Bool) : Formula n → Bool
  | .falsum => false
  | A@(.equal _ _) => v A
  | .imp A B => !propEval v A || propEval v B
  | A@(.all _) => v A

def allEqual {n : Nat} : {k : Nat} → (Fin k → Term n) → (Fin k → Term n) → Formula n
  | 0, _, _ => .imp .falsum .falsum
  | _ + 1, ts, us => conj (.equal (ts fzero) (us fzero))
      (allEqual (fun i => ts i.succ) (fun i => us i.succ))

end Formula

/-- The original defining equations, with recursion arguments ordered
    (index, previous value, parameters). -/
inductive DefiningEquation : {n : Nat} → Term n → Term n → Prop where
  | zero (n : Nat) : DefiningEquation (.app (.zero n) Term.var) Term.zero
  | proj {n : Nat} (i : Fin n) : DefiningEquation (.app (.proj i) Term.var) (.var i)
  | comp {n m : Nat} (g : Function (m + 1)) (fs : Fin (m + 1) → Function n) :
      DefiningEquation (.app (.comp g fs) Term.var)
        (.app g (fun i => .app (fs i) Term.var))
  | recZero {n : Nat} (g : Function n) (h : Function (n + 2)) :
      DefiningEquation (.app (.primRec g h) (finCase Term.zero Term.var))
        (.app g Term.var)
  | recSucc {n : Nat} (g : Function n) (h : Function (n + 2)) :
      DefiningEquation
        (.app (.primRec g h) (finCase (Term.succ (.var fzero)) (fun i => .var i.succ)))
        (.app h (finCase (.var fzero)
          (finCase (.app (.primRec g h) Term.var) (fun i => .var i.succ))))

/-- The nonlogical axioms are closed sentences, not only ground equations. -/
inductive Axiom : Formula 0 → Prop where
  | defining {n : Nat} {t u : Term n} : DefiningEquation t u → Axiom (.close (.equal t u))
  | succNeZero : Axiom (.close (.neg (.equal (Term.succ (.var (fzero : Fin 1))) Term.zero)))
  | succInjective : Axiom (.close (.imp
      (.equal (Term.succ (.var (fzero : Fin 2))) (Term.succ (.var ((fzero : Fin 1).succ))))
      (.equal (.var (fzero : Fin 2)) (.var ((fzero : Fin 1).succ)))))
  | induction {n : Nat} (A : Formula (n + 1)) : A.quantifierFree →
      Axiom (.close (.imp
        (.conj (A.instantiate Term.zero)
          (.all (.imp A (A.subst (finCase (Term.succ (.var fzero)) (fun i => .var i.succ))))))
        (.all A)))

inductive LogicalAxiom : {n : Nat} → Formula n → Prop where
  | tautology {n : Nat} (A : Formula n) : (∀ v, A.propEval v = true) → LogicalAxiom A
  | allSpec {n : Nat} (A : Formula (n + 1)) (t : Term n) :
      LogicalAxiom (.imp (.all A) (A.instantiate t))
  | allDist {n : Nat} (A : Formula n) (B : Formula (n + 1)) :
      LogicalAxiom (.imp (.all (.imp (A.rename Fin.succ) B)) (.imp A (.all B)))
  | eqRefl {n : Nat} (t : Term n) : LogicalAxiom (.equal t t)
  | eqSymm {n : Nat} (t u : Term n) : LogicalAxiom (.imp (.equal t u) (.equal u t))
  | eqTrans {n : Nat} (t u v : Term n) :
      LogicalAxiom (.imp (.equal t u) (.imp (.equal u v) (.equal t v)))
  | functionCongr {n k : Nat} (f : Function k) (ts us : Fin k → Term n) :
      LogicalAxiom (.imp (.allEqual ts us) (.equal (.app f ts) (.app f us)))

/-- Finite classical Hilbert derivations from the closed PRA axioms. -/
inductive Derivation : {n : Nat} → Formula n → Type where
  | logical {n : Nat} {A : Formula n} : LogicalAxiom A → Derivation A
  | axiom {n : Nat} (A : Formula 0) : Axiom A →
      Derivation (A.rename (fun i => Fin.elim0 i) : Formula n)
  | mp {n : Nat} {A B : Formula n} : Derivation A → Derivation (.imp A B) → Derivation B
  | gen {n : Nat} {A : Formula (n + 1)} : Derivation A → Derivation (.all A)

def Consistent : Prop := ¬ Nonempty (Derivation (Formula.falsum : Formula 0))

end StandardPRA

namespace Horn

/-- Cantor pairing, with the same right-coordinate convention as the machine. -/
def pair (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

def compose (a b : Nat) : Nat := 4 * pair a b
def pairing (a b : Nat) : Nat := 4 * pair a b + 3
def iterate (a b : Nat) : Nat := 4 * pair a b + 2
def equal (a b : Nat) : Nat := 4 * pair a b + 2
def imp (a b : Nat) : Nat := 4 * pair a b

def zero : Nat := 0
def succ : Nat := 5
def left : Nat := 1
def right : Nat := 9
def identity : Nat := pairing left right
def base : Nat := pairing zero identity
def advance : Nat := pairing (compose succ left) right

attribute [local irreducible] compose pairing iterate equal imp identity base advance

/-- Exactly the eleven retained PRA243 Horn schemas, with arbitrary raw
    numeric parameters, and modus ponens. No equality rule is implicit. -/
inductive Derivation : Nat → Type where
  | assoc (a b c : Nat) : Derivation
      (equal (compose (compose a b) c) (compose a (compose b c)))
  | zero (a : Nat) : Derivation (equal (compose zero a) zero)
  | left (a b : Nat) : Derivation (equal (compose left (pairing a b)) a)
  | right (a b : Nat) : Derivation (equal (compose right (pairing a b)) b)
  | iterBase (a b : Nat) : Derivation (equal (compose (iterate a b) base) a)
  | iterStep (a b : Nat) : Derivation
      (equal (compose (iterate a b) advance) (compose b (iterate a b)))
  | commonOrigin (a b c : Nat) : Derivation
      (imp (equal c a) (imp (equal c b) (equal a b)))
  | composeFirst (a b c : Nat) : Derivation
      (imp (equal a b) (equal (compose a c) (compose b c)))
  | composeSecond (a b c : Nat) : Derivation
      (imp (equal a b) (equal (compose c a) (compose c b)))
  | pairExt (a b : Nat) : Derivation
      (imp (equal (compose left a) (compose left b))
        (imp (equal (compose right a) (compose right b)) (equal a b)))
  | iterUnique (a b c : Nat) : Derivation
      (imp (equal (compose a base) b)
        (imp (equal (compose a advance) (compose c a)) (equal a (iterate b c))))
  | mp {a b : Nat} : Derivation a → Derivation (imp a b) → Derivation b

end Horn

end PRA243

namespace PRA243

/-- The accepted dense binary table. States 0 through 242 work; 243 halts.
    Initial state 0, with the entire tape blank. -/
def machine : M6.Zip.TMN
  | 0, b => if b then some (true, true, 61) else some (true, true, 1)
  | 1, b => if b then some (true, true, 1) else some (true, true, 82)
  | 2, b => if b then some (true, false, 3) else some (false, false, 2)
  | 3, b => if b then some (true, false, 3) else some (false, false, 4)
  | 4, b => if b then some (true, false, 3) else some (false, false, 6)
  | 5, b => if b then some (false, false, 5) else some (true, true, 7)
  | 6, b => if b then some (true, false, 3) else some (false, false, 9)
  | 7, b => if b then some (false, true, 10) else some (false, true, 7)
  | 8, b => if b then some (true, true, 13) else some (false, true, 14)
  | 9, b => if b then some (true, false, 3) else some (false, false, 15)
  | 10, b => if b then some (false, true, 10) else some (false, false, 16)
  | 11, b => if b then some (true, true, 18) else some (false, false, 26)
  | 12, b => if b then some (true, true, 20) else some (false, true, 19)
  | 13, b => if b then some (true, false, 31) else some (false, false, 79)
  | 14, b => if b then some (false, true, 22) else some (false, false, 11)
  | 15, b => if b then some (true, false, 3) else some (false, false, 23)
  | 16, b => if b then some (false, false, 2) else some (true, false, 2)
  | 17, b => if b then some (false, true, 32) else some (false, true, 24)
  | 18, b => if b then some (false, false, 95) else some (false, true, 84)
  | 19, b => if b then some (true, true, 29) else some (false, true, 28)
  | 20, b => if b then some (true, true, 31) else some (false, true, 30)
  | 21, b => if b then some (false, true, 57) else some (false, true, 24)
  | 22, b => if b then some (true, true, 22) else some (false, true, 33)
  | 23, b => if b then some (true, false, 3) else some (false, false, 34)
  | 24, b => if b then some (false, true, 1) else some (false, false, 35)
  | 25, b => if b then some (true, true, 25) else some (false, true, 36)
  | 26, b => if b then some (true, true, 41) else some (false, true, 122)
  | 27, b => if b then some (false, false, 39) else some (false, true, 38)
  | 28, b => if b then some (true, true, 41) else some (false, true, 40)
  | 29, b => if b then some (true, true, 43) else some (false, true, 42)
  | 30, b => if b then some (true, true, 45) else some (false, true, 44)
  | 31, b => if b then some (true, true, 46) else some (false, true, 21)
  | 32, b => if b then some (true, true, 32) else some (false, true, 47)
  | 33, b => if b then some (true, true, 33) else some (false, true, 32)
  | 34, b => if b then some (true, false, 3) else some (false, false, 69)
  | 35, b => if b then some (true, false, 2) else some (true, true, 35)
  | 36, b => if b then some (true, true, 36) else some (false, true, 49)
  | 37, b => if b then some (true, true, 20) else some (false, true, 28)
  | 38, b => if b then some (false, true, 36) else some (false, false, 11)
  | 39, b => if b then some (true, false, 51) else some (false, false, 5)
  | 40, b => if b then some (false, true, 25) else some (false, true, 24)
  | 41, b => if b then some (false, false, 16) else some (false, true, 13)
  | 42, b => if b then some (true, true, 54) else some (false, true, 53)
  | 43, b => if b then some (true, true, 56) else some (false, true, 55)
  | 44, b => if b then some (false, true, 52) else some (false, true, 24)
  | 45, b => if b then some (true, true, 59) else some (false, true, 58)
  | 46, b => if b then some (false, false, 16) else some (false, true, 60)
  | 47, b => if b then some (true, true, 47) else some (false, true, 25)
  | 48, b => if b then some (false, true, 61) else some (false, false, 35)
  | 49, b => if b then some (true, true, 49) else some (false, true, 16)
  | 50, b => if b then some (true, true, 64) else some (false, true, 63)
  | 51, b => if b then some (true, false, 51) else some (false, false, 39)
  | 52, b => if b then some (true, true, 52) else some (false, true, 22)
  | 53, b => if b then some (false, true, 49) else some (false, false, 11)
  | 54, b => if b then some (false, false, 16) else some (false, true, 58)
  | 55, b => if b then some (true, true, 66) else some (false, true, 65)
  | 56, b => if b then some (true, true, 67) else some (false, true, 59)
  | 57, b => if b then some (true, true, 57) else some (false, true, 52)
  | 58, b => if b then some (false, true, 25) else some (false, true, 48)
  | 59, b => if b then some (true, false, 68) else some (false, false, 28)
  | 60, b => if b then some (true, false, 30) else some (false, false, 102)
  | 61, b => if b then some (true, true, 61) else some (false, true, 0)
  | 62, b => if b then some (true, false, 51) else some (true, true, 125)
  | 63, b => if b then some (true, true, 243) else some (false, true, 70)
  | 64, b => if b then some (true, true, 31) else some (false, false, 126)
  | 65, b => if b then some (true, true, 60) else some (false, true, 40)
  | 66, b => if b then some (true, true, 71) else some (false, false, 79)
  | 67, b => if b then some (true, false, 72) else some (false, true, 53)
  | 68, b => if b then some (true, true, 74) else some (false, true, 73)
  | 69, b => if b then some (true, true, 75) else some (false, true, 69)
  | 70, b => if b then some (true, true, 77) else some (false, true, 76)
  | 71, b => if b then some (true, false, 110) else some (false, true, 79)
  | 72, b => if b then some (true, true, 54) else some (false, false, 98)
  | 73, b => if b then some (false, true, 33) else some (false, true, 48)
  | 74, b => if b then some (false, false, 41) else some (false, true, 81)
  | 75, b => if b then some (true, true, 132) else some (false, true, 50)
  | 76, b => if b then some (true, true, 21) else some (false, true, 130)
  | 77, b => if b then some (true, true, 90) else some (false, true, 101)
  | 78, b => if b then some (true, true, 93) else some (false, true, 92)
  | 79, b => if b then some (true, true, 72) else some (false, true, 73)
  | 80, b => if b then some (true, true, 119) else some (false, true, 91)
  | 81, b => if b then some (true, true, 96) else some (false, true, 95)
  | 82, b => if b then some (false, true, 1) else some (false, true, 62)
  | 83, b => if b then some (true, true, 97) else some (false, true, 27)
  | 84, b => if b then some (true, true, 88) else some (false, true, 89)
  | 85, b => if b then some (true, false, 85) else some (true, false, 99)
  | 86, b => if b then some (true, true, 100) else some (false, true, 19)
  | 87, b => if b then some (true, true, 58) else some (false, true, 58)
  | 88, b => if b then some (true, true, 115) else some (false, true, 117)
  | 89, b => if b then some (true, true, 134) else some (false, false, 26)
  | 90, b => if b then some (false, false, 131) else some (false, true, 95)
  | 91, b => if b then some (true, true, 103) else some (false, true, 102)
  | 92, b => if b then some (true, true, 56) else some (false, true, 67)
  | 93, b => if b then some (true, true, 104) else some (false, true, 55)
  | 94, b => if b then some (true, true, 105) else some (false, true, 21)
  | 95, b => if b then some (false, false, 10) else some (false, true, 21)
  | 96, b => if b then some (true, true, 41) else some (false, true, 59)
  | 97, b => if b then some (true, true, 8) else some (false, true, 106)
  | 98, b => if b then some (true, true, 107) else some (false, true, 91)
  | 99, b => if b then some (false, false, 85) else some (false, false, 131)
  | 100, b => if b then some (true, true, 94) else some (false, true, 108)
  | 101, b => if b then some (false, false, 2) else some (false, false, 109)
  | 102, b => if b then some (true, true, 68) else some (false, true, 38)
  | 103, b => if b then some (true, true, 110) else some (false, true, 59)
  | 104, b => if b then some (true, true, 111) else some (false, true, 59)
  | 105, b => if b then some (false, false, 16) else some (false, true, 66)
  | 106, b => if b then some (true, true, 110) else some (false, true, 14)
  | 107, b => if b then some (true, true, 112) else some (false, true, 21)
  | 108, b => if b then some (true, false, 20) else some (false, true, 113)
  | 109, b => if b then some (true, true, 65) else some (false, true, 30)
  | 110, b => if b then some (true, false, 108) else some (false, true, 38)
  | 111, b => if b then some (false, false, 16) else some (false, true, 121)
  | 112, b => if b then some (false, false, 16) else some (false, true, 114)
  | 113, b => if b then some (false, true, 47) else some (false, true, 24)
  | 114, b => if b then some (false, true, 32) else some (false, true, 48)
  | 115, b => if b then some (true, true, 86) else some (false, true, 70)
  | 116, b => if b then some (true, true, 118) else some (false, true, 19)
  | 117, b => if b then some (true, true, 28) else some (false, true, 126)
  | 118, b => if b then some (true, true, 107) else some (false, true, 122)
  | 119, b => if b then some (true, true, 86) else some (false, true, 94)
  | 120, b => if b then some (true, true, 98) else some (false, true, 83)
  | 121, b => if b then some (true, true, 87) else some (false, true, 87)
  | 122, b => if b then some (true, false, 109) else some (false, true, 17)
  | 123, b => if b then some (true, true, 101) else some (false, true, 70)
  | 124, b => if b then some (true, true, 108) else some (false, true, 96)
  | 125, b => if b then some (true, false, 99) else some (true, false, 39)
  | 126, b => if b then some (true, true, 78) else some (false, true, 80)
  | 127, b => if b then some (true, true, 133) else some (false, true, 120)
  | 128, b => if b then some (true, true, 123) else some (false, true, 124)
  | 129, b => if b then some (true, true, 128) else some (false, true, 123)
  | 130, b => if b then some (true, true, 90) else some (false, true, 44)
  | 131, b => if b then some (false, false, 131) else some (false, false, 5)
  | 132, b => if b then some (true, true, 59) else some (false, true, 127)
  | 133, b => if b then some (true, true, 37) else some (false, true, 11)
  | 134, b => if b then some (true, true, 136) else some (false, true, 135)
  | 135, b => if b then some (true, true, 87) else some (false, true, 19)
  | 136, b => if b then some (true, true, 242) else some (false, true, 137)
  | 137, b => if b then some (true, true, 122) else some (false, true, 138)
  | 138, b => if b then some (true, true, 142) else some (false, true, 139)
  | 139, b => if b then some (true, true, 140) else some (false, true, 91)
  | 140, b => if b then some (true, true, 141) else some (false, true, 31)
  | 141, b => if b then some (true, true, 94) else some (false, true, 91)
  | 142, b => if b then some (true, true, 219) else some (false, true, 143)
  | 143, b => if b then some (true, true, 241) else some (false, true, 144)
  | 144, b => if b then some (true, true, 12) else some (false, true, 86)
  | 145, b => if b then some (true, true, 147) else some (false, true, 146)
  | 146, b => if b then some (true, true, 78) else some (false, true, 116)
  | 147, b => if b then some (true, true, 146) else some (false, true, 144)
  | 148, b => if b then some (true, true, 237) else some (false, true, 225)
  | 149, b => if b then some (true, true, 205) else some (false, true, 150)
  | 150, b => if b then some (true, true, 218) else some (false, true, 151)
  | 151, b => if b then some (true, true, 154) else some (false, true, 152)
  | 152, b => if b then some (true, true, 153) else some (false, true, 19)
  | 153, b => if b then some (true, true, 78) else some (false, true, 86)
  | 154, b => if b then some (true, true, 216) else some (false, true, 155)
  | 155, b => if b then some (true, true, 199) else some (false, true, 156)
  | 156, b => if b then some (true, true, 178) else some (false, true, 157)
  | 157, b => if b then some (true, true, 228) else some (false, true, 19)
  | 158, b => if b then some (true, true, 175) else some (false, true, 159)
  | 159, b => if b then some (true, true, 165) else some (false, true, 160)
  | 160, b => if b then some (true, true, 162) else some (false, true, 161)
  | 161, b => if b then some (true, true, 58) else some (false, true, 19)
  | 162, b => if b then some (true, true, 163) else some (false, true, 86)
  | 163, b => if b then some (true, true, 229) else some (false, true, 12)
  | 164, b => if b then some (true, true, 87) else some (false, true, 58)
  | 165, b => if b then some (true, true, 162) else some (false, true, 166)
  | 166, b => if b then some (true, true, 168) else some (false, true, 167)
  | 167, b => if b then some (true, true, 227) else some (false, true, 86)
  | 168, b => if b then some (true, true, 169) else some (false, true, 19)
  | 169, b => if b then some (true, true, 170) else some (false, true, 58)
  | 170, b => if b then some (true, true, 171) else some (false, true, 58)
  | 171, b => if b then some (true, true, 172) else some (false, true, 58)
  | 172, b => if b then some (true, true, 173) else some (false, true, 58)
  | 173, b => if b then some (true, true, 174) else some (false, true, 58)
  | 174, b => if b then some (true, true, 164) else some (false, true, 58)
  | 175, b => if b then some (true, true, 177) else some (false, true, 176)
  | 176, b => if b then some (true, true, 227) else some (false, true, 12)
  | 177, b => if b then some (true, true, 176) else some (false, true, 86)
  | 178, b => if b then some (true, true, 194) else some (false, true, 179)
  | 179, b => if b then some (true, true, 184) else some (false, true, 180)
  | 180, b => if b then some (true, true, 183) else some (false, true, 181)
  | 181, b => if b then some (true, true, 182) else some (false, true, 19)
  | 182, b => if b then some (true, true, 168) else some (false, true, 161)
  | 183, b => if b then some (true, true, 167) else some (false, true, 231)
  | 184, b => if b then some (true, true, 191) else some (false, true, 185)
  | 185, b => if b then some (true, true, 186) else some (false, true, 177)
  | 186, b => if b then some (true, true, 188) else some (false, true, 187)
  | 187, b => if b then some (true, true, 173) else some (false, true, 19)
  | 188, b => if b then some (true, true, 190) else some (false, true, 189)
  | 189, b => if b then some (true, true, 78) else some (false, true, 161)
  | 190, b => if b then some (true, true, 229) else some (false, true, 168)
  | 191, b => if b then some (true, true, 192) else some (false, true, 12)
  | 192, b => if b then some (true, true, 193) else some (false, true, 177)
  | 193, b => if b then some (true, true, 167) else some (false, true, 232)
  | 194, b => if b then some (true, true, 196) else some (false, true, 195)
  | 195, b => if b then some (true, true, 175) else some (false, true, 116)
  | 196, b => if b then some (true, true, 197) else some (false, true, 239)
  | 197, b => if b then some (true, true, 198) else some (false, true, 177)
  | 198, b => if b then some (true, true, 146) else some (false, true, 86)
  | 199, b => if b then some (true, true, 202) else some (false, true, 200)
  | 200, b => if b then some (true, true, 201) else some (false, true, 12)
  | 201, b => if b then some (true, true, 226) else some (false, true, 116)
  | 202, b => if b then some (true, true, 215) else some (false, true, 233)
  | 203, b => if b then some (true, true, 209) else some (false, true, 204)
  | 204, b => if b then some (true, true, 206) else some (false, true, 205)
  | 205, b => if b then some (true, true, 153) else some (false, true, 116)
  | 206, b => if b then some (true, true, 235) else some (false, true, 207)
  | 207, b => if b then some (true, true, 208) else some (false, true, 116)
  | 208, b => if b then some (true, true, 226) else some (false, true, 12)
  | 209, b => if b then some (true, true, 213) else some (false, true, 210)
  | 210, b => if b then some (true, true, 212) else some (false, true, 211)
  | 211, b => if b then some (true, true, 208) else some (false, true, 161)
  | 212, b => if b then some (true, true, 153) else some (false, true, 168)
  | 213, b => if b then some (true, true, 177) else some (false, true, 214)
  | 214, b => if b then some (true, true, 208) else some (false, true, 168)
  | 215, b => if b then some (true, true, 86) else some (false, true, 239)
  | 216, b => if b then some (true, true, 217) else some (false, true, 181)
  | 217, b => if b then some (true, true, 176) else some (false, true, 231)
  | 218, b => if b then some (true, true, 186) else some (false, true, 86)
  | 219, b => if b then some (true, true, 223) else some (false, true, 220)
  | 220, b => if b then some (true, true, 221) else some (false, true, 116)
  | 221, b => if b then some (true, true, 222) else some (false, true, 238)
  | 222, b => if b then some (true, true, 19) else some (false, true, 239)
  | 223, b => if b then some (true, true, 189) else some (false, true, 224)
  | 224, b => if b then some (true, true, 227) else some (false, true, 187)
  | 225, b => if b then some (true, true, 149) else some (false, true, 226)
  | 226, b => if b then some (true, true, 227) else some (false, true, 78)
  | 227, b => if b then some (true, true, 87) else some (false, true, 78)
  | 228, b => if b then some (true, true, 158) else some (false, true, 227)
  | 229, b => if b then some (true, true, 78) else some (false, true, 230)
  | 230, b => if b then some (true, true, 164) else some (false, true, 78)
  | 231, b => if b then some (true, true, 229) else some (false, true, 230)
  | 232, b => if b then some (true, true, 116) else some (false, true, 226)
  | 233, b => if b then some (true, true, 203) else some (false, true, 234)
  | 234, b => if b then some (true, true, 177) else some (false, true, 78)
  | 235, b => if b then some (true, true, 153) else some (false, true, 236)
  | 236, b => if b then some (true, true, 161) else some (false, true, 78)
  | 237, b => if b then some (true, true, 144) else some (false, true, 227)
  | 238, b => if b then some (true, true, 227) else some (false, true, 227)
  | 239, b => if b then some (true, true, 78) else some (false, false, 241)
  | 240, b => if b then some (true, true, 145) else some (false, true, 78)
  | 241, b => if b then some (true, true, 148) else some (false, true, 240)
  | 242, b => if b then some (false, false, 131) else some (false, true, 129)
  | _, _ => none

end PRA243
