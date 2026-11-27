module
public import M6.Zip

/-!
Exact K214 endpoint meanings.

The dense binary machine has 214 working states, start 0, and halt index 214.
Its accepted table SHA256 is:
8a595408e27c80a7c743275bc2401d02053cf8424ccf41874a31072ff724ab4f

The ZFC formula syntax, finite classical derivation calculus and axiom
formulas are literal excerpts from VladimirReshetnikov/ProveIt at
c9dc79323429112c698100f3226a6e4d56c8b782. The source-location comments
below identify the retained definitions; no definition body is changed.
This module states no machine simulation or consistency theorem.
-/

@[expose] public section

namespace K214.Literal

/-- In state order, with the false row before the true row. -/
def rows : Array (Bool × Bool × Nat) := #[
  (true, true, 1), (true, true, 61), -- state 0, reads false and true
  (true, true, 82), (true, true, 1), -- state 1, reads false and true
  (false, false, 2), (true, false, 3), -- state 2, reads false and true
  (false, false, 4), (true, false, 3), -- state 3, reads false and true
  (false, false, 6), (true, false, 3), -- state 4, reads false and true
  (true, true, 7), (false, false, 5), -- state 5, reads false and true
  (false, false, 9), (true, false, 3), -- state 6, reads false and true
  (false, true, 7), (false, true, 10), -- state 7, reads false and true
  (false, true, 14), (true, true, 13), -- state 8, reads false and true
  (false, false, 15), (true, false, 3), -- state 9, reads false and true
  (false, false, 16), (false, true, 10), -- state 10, reads false and true
  (false, false, 26), (true, true, 127), -- state 11, reads false and true
  (false, true, 19), (true, true, 20), -- state 12, reads false and true
  (false, false, 79), (true, false, 31), -- state 13, reads false and true
  (false, false, 11), (false, true, 22), -- state 14, reads false and true
  (false, false, 23), (true, false, 3), -- state 15, reads false and true
  (true, false, 2), (false, false, 2), -- state 16, reads false and true
  (false, true, 24), (false, true, 32), -- state 17, reads false and true
  (false, true, 84), (true, true, 59), -- state 18, reads false and true
  (false, true, 28), (true, true, 29), -- state 19, reads false and true
  (false, true, 30), (true, true, 31), -- state 20, reads false and true
  (false, true, 24), (false, true, 57), -- state 21, reads false and true
  (false, true, 33), (true, true, 22), -- state 22, reads false and true
  (false, false, 34), (true, false, 3), -- state 23, reads false and true
  (false, false, 35), (false, true, 1), -- state 24, reads false and true
  (false, true, 36), (true, true, 25), -- state 25, reads false and true
  (false, true, 122), (true, true, 41), -- state 26, reads false and true
  (false, true, 38), (false, false, 39), -- state 27, reads false and true
  (false, true, 40), (true, true, 41), -- state 28, reads false and true
  (false, true, 42), (true, true, 43), -- state 29, reads false and true
  (false, true, 44), (true, true, 45), -- state 30, reads false and true
  (false, true, 21), (true, true, 46), -- state 31, reads false and true
  (false, true, 47), (true, true, 32), -- state 32, reads false and true
  (false, true, 32), (true, true, 33), -- state 33, reads false and true
  (false, false, 69), (true, false, 3), -- state 34, reads false and true
  (true, true, 35), (true, false, 2), -- state 35, reads false and true
  (false, true, 49), (true, true, 36), -- state 36, reads false and true
  (false, true, 28), (true, true, 20), -- state 37, reads false and true
  (false, false, 11), (false, true, 36), -- state 38, reads false and true
  (false, false, 5), (true, false, 51), -- state 39, reads false and true
  (false, true, 24), (false, true, 25), -- state 40, reads false and true
  (false, true, 13), (false, false, 16), -- state 41, reads false and true
  (false, true, 53), (true, true, 54), -- state 42, reads false and true
  (false, true, 55), (true, true, 56), -- state 43, reads false and true
  (false, true, 24), (false, true, 52), -- state 44, reads false and true
  (false, true, 58), (true, true, 59), -- state 45, reads false and true
  (false, true, 60), (false, false, 16), -- state 46, reads false and true
  (false, true, 25), (true, true, 47), -- state 47, reads false and true
  (false, false, 35), (false, true, 61), -- state 48, reads false and true
  (false, true, 16), (true, true, 49), -- state 49, reads false and true
  (false, true, 63), (true, true, 64), -- state 50, reads false and true
  (false, false, 39), (true, false, 51), -- state 51, reads false and true
  (false, true, 22), (true, true, 52), -- state 52, reads false and true
  (false, false, 11), (false, true, 49), -- state 53, reads false and true
  (false, true, 58), (false, false, 16), -- state 54, reads false and true
  (false, true, 65), (true, true, 66), -- state 55, reads false and true
  (false, true, 59), (true, true, 67), -- state 56, reads false and true
  (false, true, 52), (true, true, 57), -- state 57, reads false and true
  (false, true, 48), (false, true, 25), -- state 58, reads false and true
  (false, false, 28), (true, false, 68), -- state 59, reads false and true
  (false, false, 102), (true, false, 30), -- state 60, reads false and true
  (false, true, 0), (true, true, 61), -- state 61, reads false and true
  (true, true, 125), (true, false, 51), -- state 62, reads false and true
  (false, true, 70), (true, true, 214), -- state 63, reads false and true
  (false, false, 126), (true, true, 31), -- state 64, reads false and true
  (false, true, 40), (true, true, 60), -- state 65, reads false and true
  (false, false, 79), (true, true, 71), -- state 66, reads false and true
  (false, true, 53), (true, false, 72), -- state 67, reads false and true
  (false, true, 73), (true, true, 74), -- state 68, reads false and true
  (false, true, 69), (true, true, 75), -- state 69, reads false and true
  (false, true, 76), (true, true, 77), -- state 70, reads false and true
  (false, true, 79), (true, false, 110), -- state 71, reads false and true
  (false, false, 98), (true, true, 54), -- state 72, reads false and true
  (false, true, 48), (false, true, 33), -- state 73, reads false and true
  (false, true, 81), (false, false, 41), -- state 74, reads false and true
  (false, true, 50), (true, true, 18), -- state 75, reads false and true
  (false, true, 130), (true, true, 21), -- state 76, reads false and true
  (false, true, 101), (true, true, 90), -- state 77, reads false and true
  (false, true, 92), (true, true, 93), -- state 78, reads false and true
  (false, true, 73), (true, true, 72), -- state 79, reads false and true
  (false, true, 91), (true, true, 119), -- state 80, reads false and true
  (false, true, 95), (true, true, 96), -- state 81, reads false and true
  (false, true, 62), (false, true, 1), -- state 82, reads false and true
  (false, true, 27), (true, true, 97), -- state 83, reads false and true
  (false, true, 120), (true, true, 89), -- state 84, reads false and true
  (true, false, 99), (true, false, 85), -- state 85, reads false and true
  (false, true, 19), (true, true, 100), -- state 86, reads false and true
  (false, true, 58), (true, true, 58), -- state 87, reads false and true
  (false, true, 117), (true, true, 115), -- state 88, reads false and true
  (false, true, 11), (true, true, 37), -- state 89, reads false and true
  (false, true, 95), (false, false, 131), -- state 90, reads false and true
  (false, true, 102), (true, true, 103), -- state 91, reads false and true
  (false, true, 67), (true, true, 56), -- state 92, reads false and true
  (false, true, 55), (true, true, 104), -- state 93, reads false and true
  (false, true, 21), (true, true, 105), -- state 94, reads false and true
  (false, true, 21), (false, false, 10), -- state 95, reads false and true
  (false, true, 59), (true, true, 41), -- state 96, reads false and true
  (false, true, 106), (true, true, 8), -- state 97, reads false and true
  (false, true, 91), (true, true, 107), -- state 98, reads false and true
  (false, false, 131), (false, false, 85), -- state 99, reads false and true
  (false, true, 108), (true, true, 94), -- state 100, reads false and true
  (false, false, 109), (false, false, 2), -- state 101, reads false and true
  (false, true, 38), (true, true, 68), -- state 102, reads false and true
  (false, true, 59), (true, true, 110), -- state 103, reads false and true
  (false, true, 59), (true, true, 111), -- state 104, reads false and true
  (false, true, 66), (false, false, 16), -- state 105, reads false and true
  (false, true, 14), (true, true, 110), -- state 106, reads false and true
  (false, true, 21), (true, true, 112), -- state 107, reads false and true
  (false, true, 113), (true, false, 20), -- state 108, reads false and true
  (false, true, 30), (true, true, 65), -- state 109, reads false and true
  (false, true, 38), (true, false, 108), -- state 110, reads false and true
  (false, true, 121), (false, false, 16), -- state 111, reads false and true
  (false, true, 114), (false, false, 16), -- state 112, reads false and true
  (false, true, 24), (false, true, 47), -- state 113, reads false and true
  (false, true, 48), (false, true, 32), -- state 114, reads false and true
  (false, true, 70), (true, true, 86), -- state 115, reads false and true
  (false, true, 19), (true, true, 118), -- state 116, reads false and true
  (false, true, 126), (true, true, 28), -- state 117, reads false and true
  (false, true, 122), (true, true, 107), -- state 118, reads false and true
  (false, true, 94), (true, true, 86), -- state 119, reads false and true
  (false, true, 83), (true, true, 98), -- state 120, reads false and true
  (false, true, 87), (true, true, 87), -- state 121, reads false and true
  (false, true, 17), (true, false, 109), -- state 122, reads false and true
  (false, true, 70), (true, true, 101), -- state 123, reads false and true
  (false, true, 96), (true, true, 108), -- state 124, reads false and true
  (true, false, 39), (true, false, 99), -- state 125, reads false and true
  (false, true, 80), (true, true, 78), -- state 126, reads false and true
  (false, true, 132), (false, false, 95), -- state 127, reads false and true
  (false, true, 124), (true, true, 123), -- state 128, reads false and true
  (false, true, 123), (true, true, 128), -- state 129, reads false and true
  (false, true, 44), (true, true, 90), -- state 130, reads false and true
  (false, false, 5), (false, false, 131), -- state 131, reads false and true
  (false, true, 212), (true, true, 88), -- state 132, reads false and true
  (false, true, 163), (true, true, 134), -- state 133, reads false and true
  (false, true, 135), (true, true, 213), -- state 134, reads false and true
  (false, true, 136), (true, true, 210), -- state 135, reads false and true
  (false, true, 64), (true, true, 137), -- state 136, reads false and true
  (false, true, 138), (true, true, 143), -- state 137, reads false and true
  (false, true, 12), (true, true, 139), -- state 138, reads false and true
  (false, true, 192), (true, true, 204), -- state 139, reads false and true
  (false, true, 141), (true, true, 170), -- state 140, reads false and true
  (false, true, 170), (true, true, 142), -- state 141, reads false and true
  (false, true, 12), (true, true, 161), -- state 142, reads false and true
  (false, true, 201), (true, true, 144), -- state 143, reads false and true
  (false, true, 178), (true, true, 145), -- state 144, reads false and true
  (false, true, 146), (true, true, 207), -- state 145, reads false and true
  (false, true, 185), (true, true, 147), -- state 146, reads false and true
  (false, true, 148), (true, true, 206), -- state 147, reads false and true
  (false, true, 149), (true, true, 155), -- state 148, reads false and true
  (false, true, 12), (true, true, 150), -- state 149, reads false and true
  (false, true, 151), (true, true, 152), -- state 150, reads false and true
  (false, true, 116), (true, true, 160), -- state 151, reads false and true
  (false, true, 153), (true, true, 154), -- state 152, reads false and true
  (false, true, 86), (true, true, 151), -- state 153, reads false and true
  (false, true, 78), (true, true, 175), -- state 154, reads false and true
  (false, true, 156), (true, true, 194), -- state 155, reads false and true
  (false, true, 185), (true, true, 157), -- state 156, reads false and true
  (false, true, 158), (true, true, 158), -- state 157, reads false and true
  (false, true, 116), (true, true, 159), -- state 158, reads false and true
  (false, true, 78), (true, true, 162), -- state 159, reads false and true
  (false, true, 78), (true, true, 58), -- state 160, reads false and true
  (false, true, 160), (true, true, 58), -- state 161, reads false and true
  (false, true, 86), (true, true, 161), -- state 162, reads false and true
  (false, true, 12), (true, true, 162), -- state 163, reads false and true
  (false, true, 86), (true, true, 166), -- state 164, reads false and true
  (false, true, 116), (true, true, 166), -- state 165, reads false and true
  (false, false, 184), (true, true, 78), -- state 166, reads false and true
  (false, true, 166), (true, true, 163), -- state 167, reads false and true
  (false, true, 165), (true, true, 167), -- state 168, reads false and true
  (false, true, 164), (true, true, 168), -- state 169, reads false and true
  (false, true, 19), (true, true, 186), -- state 170, reads false and true
  (false, true, 170), (true, true, 162), -- state 171, reads false and true
  (false, true, 171), (true, true, 170), -- state 172, reads false and true
  (false, true, 169), (true, true, 193), -- state 173, reads false and true
  (false, true, 126), (true, true, 173), -- state 174, reads false and true
  (false, true, 116), (true, true, 161), -- state 175, reads false and true
  (false, true, 12), (true, true, 175), -- state 176, reads false and true
  (false, true, 162), (true, true, 163), -- state 177, reads false and true
  (false, true, 175), (true, true, 78), -- state 178, reads false and true
  (false, true, 86), (true, true, 160), -- state 179, reads false and true
  (false, true, 178), (true, true, 208), -- state 180, reads false and true
  (false, true, 176), (true, true, 199), -- state 181, reads false and true
  (false, true, 174), (true, true, 181), -- state 182, reads false and true
  (false, true, 78), (true, true, 182), -- state 183, reads false and true
  (false, true, 183), (true, true, 176), -- state 184, reads false and true
  (false, true, 116), (true, true, 179), -- state 185, reads false and true
  (false, true, 58), (true, false, 209), -- state 186, reads false and true
  (false, true, 167), (true, true, 58), -- state 187, reads false and true
  (false, true, 186), (true, true, 187), -- state 188, reads false and true
  (false, true, 165), (true, true, 188), -- state 189, reads false and true
  (false, true, 188), (true, true, 189), -- state 190, reads false and true
  (false, true, 184), (true, true, 190), -- state 191, reads false and true
  (false, true, 86), (true, true, 191), -- state 192, reads false and true
  (false, true, 172), (true, true, 166), -- state 193, reads false and true
  (false, true, 202), (true, true, 205), -- state 194, reads false and true
  (false, true, 58), (true, true, 165), -- state 195, reads false and true
  (false, true, 177), (true, true, 187), -- state 196, reads false and true
  (false, true, 195), (true, true, 196), -- state 197, reads false and true
  (false, true, 197), (true, true, 163), -- state 198, reads false and true
  (false, false, 197), (true, true, 180), -- state 199, reads false and true
  (false, true, 199), (true, true, 208), -- state 200, reads false and true
  (false, true, 198), (true, true, 200), -- state 201, reads false and true
  (false, true, 203), (true, true, 116), -- state 202, reads false and true
  (false, true, 78), (true, true, 142), -- state 203, reads false and true
  (false, true, 140), (true, true, 185), -- state 204, reads false and true
  (false, true, 203), (true, true, 170), -- state 205, reads false and true
  (false, true, 159), (true, true, 156), -- state 206, reads false and true
  (false, true, 170), (true, true, 154), -- state 207, reads false and true
  (false, true, 12), (true, true, 179), -- state 208, reads false and true
  (false, true, 204), (true, true, 126), -- state 209, reads false and true
  (false, true, 166), (true, true, 211), -- state 210, reads false and true
  (false, true, 170), (true, true, 122), -- state 211, reads false and true
  (false, true, 17), (true, true, 133), -- state 212, reads false and true
  (false, true, 129), (false, false, 131) -- state 213, reads false and true
]

/-- The supplied partial binary transition table; absent rows halt. -/
def machine (q : Nat) (read : Bool) : Option (Bool × Bool × Nat) :=
  rows[q * 2 + (if read then 1 else 0)]?

/-- State zero on the all-zero two-way tape. -/
def blank : M6.Zip.Conf := M6.Zip.zc 0 [] []

end K214.Literal

namespace SetTheory

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:89-102
inductive Form : Type
  | fMem : Nat → Nat → Form
  | fEq  : Nat → Nat → Form
  | fBot : Form
  | fImp : Form → Form → Form
  | fAnd : Form → Form → Form
  | fOr  : Form → Form → Form
  | fAll : Form → Form
  | fEx  : Form → Form
  deriving Repr, DecidableEq

open Form

def fIff (a b : Form) : Form := fAnd (fImp a b) (fImp b a)

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:106-118
def up (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => r k + 1

def rename (r : Nat → Nat) : Form → Form
  | fMem i j => fMem (r i) (r j)
  | fEq i j  => fEq (r i) (r j)
  | fBot     => fBot
  | fImp a b => fImp (rename r a) (rename r b)
  | fAnd a b => fAnd (rename r a) (rename r b)
  | fOr a b  => fOr (rename r a) (rename r b)
  | fAll a   => fAll (rename (up r) a)
  | fEx a    => fEx (rename (up r) a)

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:121-123
def inst (k : Nat) : Nat → Nat
  | 0 => k
  | m+1 => m

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:236-244
def bound : Form → Nat
  | fMem i j => (i+1) + (j+1)
  | fEq i j  => (i+1) + (j+1)
  | fBot     => 0
  | fImp a b => bound a + bound b
  | fAnd a b => bound a + bound b
  | fOr a b  => bound a + bound b
  | fAll a   => bound a
  | fEx a    => bound a

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:344-346
def closeN : Nat → Form → Form
  | 0, f => f
  | k+1, f => closeN k (fAll f)

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Fol.lean:361-361
def sealF (f : Form) : Form := closeN (bound f) f

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Calculus.lean:33-55
inductive Prov : List Form → Form → Prop
  | P_ass    : ∀ G a, a ∈ G → Prov G a
  | P_impI   : ∀ G a b, Prov (a :: G) b → Prov G (fImp a b)
  | P_impE   : ∀ G a b, Prov G (fImp a b) → Prov G a → Prov G b
  | P_botE   : ∀ G a, Prov G fBot → Prov G a
  | P_lem    : ∀ G a, Prov G (fOr a (fImp a fBot))
  | P_andI   : ∀ G a b, Prov G a → Prov G b → Prov G (fAnd a b)
  | P_andE1  : ∀ G a b, Prov G (fAnd a b) → Prov G a
  | P_andE2  : ∀ G a b, Prov G (fAnd a b) → Prov G b
  | P_orI1   : ∀ G a b, Prov G a → Prov G (fOr a b)
  | P_orI2   : ∀ G a b, Prov G b → Prov G (fOr a b)
  | P_orE    : ∀ G a b c, Prov G (fOr a b) → Prov (a :: G) c → Prov (b :: G) c →
               Prov G c
  | P_allI   : ∀ G a, Prov (G.map (rename Nat.succ)) a → Prov G (fAll a)
  | P_allE   : ∀ G a k, Prov G (fAll a) → Prov G (rename (inst k) a)
  | P_exI    : ∀ G a k, Prov G (rename (inst k) a) → Prov G (fEx a)
  | P_exE    : ∀ G a c, Prov G (fEx a) →
               Prov (a :: G.map (rename Nat.succ)) (rename Nat.succ c) → Prov G c
  | P_eqRefl : ∀ G k, Prov G (fEq k k)
  /-- Proper Leibniz: from `i = j` and `a[0:=i]` infer `a[0:=j]` (`a` is the
  property with a hole at de Bruijn 0). Gives symmetry/transitivity/congruence. -/
  | P_eqElim : ∀ G i j a,
      Prov G (fEq i j) → Prov G (rename (inst i) a) → Prov G (rename (inst j) a)

-- Literal source excerpt: Logic/FirstOrder/Lean/FirstOrder/Completeness.lean:308-309
def BProv (B : Form → Prop) (G : List Form) (phi : Form) : Prop :=
  ∃ Gb, (∀ x ∈ Gb, B x) ∧ Prov (Gb ++ G) phi

-- Literal source excerpt: SetTheory/ZF/Lean/ZF/Zf.lean:40-57
def rsep : Nat → Nat
  | 0 => 0
  | i+1 => i + 3

def rf1 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | j+2 => j + 3

def rf2 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | j+2 => j + 3

def ri : Nat → Nat
  | 0 => 1
  | 1 => 0
  | j+2 => j + 4

-- Literal source excerpt: SetTheory/ZF/Lean/ZF/Zf.lean:101-125
def Ext_form : Form :=
  fAll (fAll (fImp (fAll (fIff (fMem 0 2) (fMem 0 1))) (fEq 1 0)))
def Pair_form : Form :=
  fAll (fAll (fEx (fAll (fIff (fMem 0 1) (fOr (fEq 0 3) (fEq 0 2))))))
def Union_form : Form :=
  fAll (fEx (fAll (fIff (fMem 0 1) (fEx (fAnd (fMem 1 0) (fMem 0 3))))))
def Pow_form : Form :=
  fAll (fEx (fAll (fIff (fMem 0 1) (fAll (fImp (fMem 0 1) (fMem 0 3))))))
def Inf_form : Form :=
  fEx (fAnd
        (fEx (fAnd (fMem 0 1) (fAll (fImp (fMem 0 1) fBot))))
        (fAll (fImp (fMem 0 1)
                 (fEx (fAnd (fMem 0 2)
                         (fAll (fIff (fMem 0 1) (fOr (fMem 0 2) (fEq 0 2)))))))))
def Reg_form : Form :=
  fAll (fImp (fEx (fMem 0 1))
          (fEx (fAnd (fMem 0 1)
                  (fImp (fEx (fAnd (fMem 0 1) (fMem 0 2))) fBot))))
def Sep_form (phi : Form) : Form :=
  fAll (fEx (fAll (fIff (fMem 0 1) (fAnd (fMem 0 2) (rename rsep phi)))))
def Func_form (psi : Form) : Form :=
  fAll (fAll (fAll (fImp (fAnd (rename rf1 psi) (rename rf2 psi)) (fEq 1 0))))
def Image_form (psi : Form) : Form :=
  fAll (fEx (fAll (fIff (fMem 0 1) (fEx (fAnd (fMem 0 3) (rename ri psi))))))
def Repl_form (psi : Form) : Form := fImp (Func_form psi) (Image_form psi)

-- Literal source excerpt: SetTheory/ZF/Lean/ZF/Zf.lean:137-140
def ZFax_s (f : Form) : Prop :=
  f = sealF Ext_form ∨ f = sealF Reg_form ∨ f = sealF Pow_form ∨
  f = sealF Pair_form ∨ f = sealF Union_form ∨ f = sealF Inf_form ∨
  (∃ phi, f = sealF (Sep_form phi)) ∨ (∃ psi, f = sealF (Repl_form psi))

end SetTheory

namespace LeanProofs.BoundedZFCConsistency
open SetTheory
open SetTheory.Form

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:61-61
def fNot (a : Form) : Form := fImp a fBot

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:70-71
def Choice_nonempty : Form :=
  fAll (fImp (fMem 0 1) (fEx (fMem 0 1)))

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:78-80
def Choice_disjoint : Form :=
  fAll (fAll (fImp (fAnd (fAnd (fMem 1 2) (fMem 0 2)) (fNot (fEq 1 0)))
                   (fNot (fEx (fAnd (fMem 0 2) (fMem 0 1))))))

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:89-92
def Choice_selector : Form :=
  fAll (fImp (fMem 0 2)
          (fEx (fAnd (fAnd (fMem 0 1) (fMem 0 2))
                  (fAll (fImp (fAnd (fMem 0 2) (fMem 0 3)) (fEq 0 1))))))

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:96-97
def Choice_form : Form :=
  fAll (fImp (fAnd Choice_nonempty Choice_disjoint) (fEx Choice_selector))

-- Literal source excerpt: SetTheory/BoundedConsistency/Lean/BoundedZFCConsistency/Choice.lean:188-188
def ZFCax_s (f : Form) : Prop := ZFax_s f ∨ f = sealF Choice_form

end LeanProofs.BoundedZFCConsistency
