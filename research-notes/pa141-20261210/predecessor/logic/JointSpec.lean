module
public import HTape

/-!
# Exact numerical rules in Joint 147 notation

This restates the abstract calculus with separate definitions. It
uses the closed form of Cantor pairing, with the first operand added last.
Each rule is compared for all parameters with the port in ColBase.
-/

@[expose] public section
namespace Joint147Spec

def I (x y : Nat) := 4 * ((x+y)*(x+y+1)/2 + x) + 4
def Q (i x : Nat) := I x i + 1
def M (i j : Nat) := I i j + 2

def ordered (a d h u : Nat) :=
  I (I (I a u) d) (I (I d a) (I h a))

def fusion (a p q : Nat) :=
  I (Q a (Q p (I (I (Q a p) q) q)))
    (I (I (Q a (Q p (Q a q))) (I q p)) p)

def gate (d a h : Nat) :=
  let x := M a h
  let y := M d h
  let r := Q d a
  let v := I x (Q d x)
  let pt := I y r
  let l := I (I (I y x) r) (I (I y (I a d)) d)
  I (I v (Q d (I (Q h l) (I pt d)))) d

inductive Derives : Nat → Prop where
  | zero : Derives 0
  | ord (a d h u) : u ≤ d → Derives (ordered a d h u)
  | fuse (a p q) : Derives (fusion a p q)
  | select (d a h) : d ≠ a → d ≠ h → Derives (gate d a h)
  | mp {x y} : Derives (I x y) → Derives x → Derives y
  | gen (i) {x} : Derives x → Derives (Q i x)

open ConjectureMachines.Zf173.Logic

theorem twice_tri (x : Nat) : 2 * tri x = x * (x+1) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [tri, Nat.mul_add, ih, Nat.add_mul x 1]
    rw [Nat.mul_add x (x+1) 1, Nat.one_mul, Nat.mul_one]
    omega

theorem I_eq (x y : Nat) : I x y = cI x y := by
  rw [I,cI,cPair,pRaw,Nat.add_comm y x,← twice_tri]
  simp
theorem Q_eq (i x : Nat) : Q i x = cQ i x := by
  rw [Q,I_eq]; rfl
theorem M_eq (i j : Nat) : M i j = cM i j := by
  rw [M,I_eq]; rfl

theorem ordered_eq (a d h u : Nat) : ordered a d h u = cAxA7 a d h u := by
  simp only [ordered,I_eq,cAxA7]
theorem fusion_eq (a p q : Nat) : fusion a p q = cAxA16 q p a := by
  simp only [fusion,I_eq,Q_eq,cAxA16]
theorem gate_eq (d a h : Nat) : gate d a h = cAxG d a h := by
  simp only [gate,I_eq,Q_eq,M_eq,cAxG,cCoreQ,cMat,cVMQ,cN]

theorem exact_rules (n : Nat) : Derives n ↔ CGB2Proof n := by
  constructor
  · intro proof
    induction proof with
    | zero => exact .ax0
    | ord _ _ _ _ le => rw [ordered_eq]; exact .axA7 _ _ _ _ le
    | fuse => rw [fusion_eq]; exact .axA16 _ _ _
    | select _ _ _ e f => rw [gate_eq]; exact .axG _ _ _ e f
    | mp _ _ j k => rw [I_eq] at j; exact .mp j k
    | gen _ _ j => rw [Q_eq]; exact .gen _ j
  · intro proof
    induction proof with
    | ax0 => exact .zero
    | axA7 _ _ _ _ le => rw [← ordered_eq]; exact .ord _ _ _ _ le
    | axA16 => rw [← fusion_eq]; exact .fuse _ _ _
    | axG _ _ _ e f => rw [← gate_eq]; exact .select _ _ _ e f
    | mp _ _ j k => rw [← I_eq] at j; exact .mp j k
    | gen _ _ j => rw [← Q_eq]; exact .gen _ j

theorem refutation_iff : Derives 1 ↔ PAInterp.Proof .bot :=
  (exact_rules 1).trans PAInterp.Factor.native_iff

theorem consistency_iff : (¬ Derives 1) ↔ PAInterp.ConPA :=
  not_congr refutation_iff

#print axioms exact_rules
#print axioms refutation_iff
#print axioms consistency_iff
end Joint147Spec
