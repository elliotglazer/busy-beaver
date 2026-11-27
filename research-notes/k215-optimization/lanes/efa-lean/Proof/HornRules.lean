module
public import Champion.EFA303.Proof.HornErasure

/-!
Equality-rule extraction for the exact nineteen retained EFA303 Horn axioms.
Source: identity25-calibration.txt:41-53 and the exact frozen axioms list.
Residual implications are interpreted as curried operations, so an adapter
for a Horn firing need not itself be an axiom deriving an implication.
-/

@[expose] public section
namespace EFA303.Proof.HornRules
open Calculus
open HornErasure

-- Preserve numeric constructor structure while elaborating indexed recursors.
-- Expanding the closed row12 index would recurse through triangle 260964.
attribute [local irreducible] EFA303.Calculus.comp EFA303.Calculus.pairCode
  EFA303.Calculus.sumCode

/-- Finite equality derivations using exactly the nineteen retained Horn rules. -/
inductive Equation : Nat → Nat → Type where
  | row10 :
      (Equation (comp 17 (pairCode 25 0)) 25)
  | row0 (a b c : Nat) :
      (Equation (comp (comp a b) c) (comp a (comp b c)))
  | row1 (a : Nat) :
      (Equation (comp a 25) a)
  | row2 (a : Nat) :
      (Equation (comp 0 a) 0)
  | row3 (a b : Nat) :
      (Equation (comp 5 (pairCode a b)) a)
  | row4 (a b : Nat) :
      (Equation (comp 9 (pairCode a b)) b)
  | row6 (a b : Nat) :
      (Equation (comp (sumCode a b) (pairCode 0 25)) a)
  | row7 (a b : Nat) :
      (Equation (comp (sumCode a b) (pairCode (comp 1 5) 9)) (comp 13 (pairCode (sumCode a b) b)))
  | row8 :
      (Equation (comp 13 (pairCode 25 0)) 25)
  | row9 :
      (Equation (comp 13 (pairCode 5 (comp 1 9))) (comp 1 13))
  | row11 :
      (Equation (comp 17 (pairCode 0 25)) 0)
  | row12 :
      (Equation (comp 17 (pairCode (comp 1 5) (comp 1 9))) 17)
  | row13 :
      (Equation (comp 21 0) (comp 1 0))
  | row14 :
      (Equation (comp 21 1) (comp 13 (pairCode 21 21)))
  | row15 (a b c : Nat)
      (h0 : (Equation c a))
      (h1 : (Equation c b)) :
      (Equation a b)
  | row16 (a b c : Nat)
      (h0 : (Equation a b)) :
      (Equation (comp a c) (comp b c))
  | row17 (a b c : Nat)
      (h0 : (Equation a b)) :
      (Equation (comp c a) (comp c b))
  | row18 (a b : Nat)
      (h0 : (Equation (comp 5 a) (comp 5 b)))
      (h1 : (Equation (comp 9 a) (comp 9 b))) :
      (Equation a b)
  | row19 (a b c : Nat)
      (h0 : (Equation (comp a (pairCode 0 25)) (comp b (pairCode 0 25))))
      (h1 : (Equation (comp a (pairCode (comp 1 5) 9)) (comp c (pairCode 5 (pairCode a 9)))))
      (h2 : (Equation (comp c (pairCode 5 (pairCode b 9))) (comp b (pairCode (comp 1 5) 9)))) :
      (Equation a b)

/-- A residual Horn spine acts on equality premises until it yields an equality. -/
def Holds (R : Nat → Nat → Prop) : Spine → Prop
  | .equal a b => R a b
  | .arrow a b tail => R a b → Holds R tail

/-- Numeric formulas retain their precise Horn shape and the operation it denotes. -/
def Realizes (R : Nat → Nat → Prop) (f : Nat) : Prop :=
  ∃ s : Spine, s.encode = f ∧ Holds R s

private theorem eqCode_injective {a b c d : Nat}
    (h : eqCode a b = eqCode c d) : a = c ∧ b = d := by
  have hp : M6.Source.Cantor.pair a b = M6.Source.Cantor.pair c d := by
    unfold eqCode at h
    omega
  exact M6.Source.Cantor.pair_injective hp

/-- An encoded equality has no alternative implication interpretation. -/
theorem realizes_equal {R : Nat → Nat → Prop} {a b : Nat}
    (h : Realizes R (eqCode a b)) : R a b := by
  rcases h with ⟨s, hs, hh⟩
  cases s with
  | equal u v =>
      change eqCode u v = eqCode a b at hs
      obtain ⟨rfl, rfl⟩ := eqCode_injective hs
      exact hh
  | arrow u v tail =>
      exact False.elim (imp_ne_equal (eqCode u v) tail.encode a b hs)

/-- MP applies the residual operation to the forced equality premise. -/
theorem realizes_mp {R : Nat → Nat → Prop} {a b : Nat}
    (ha : Realizes R a) (hm : Realizes R (imp a b)) : Realizes R b := by
  rcases hm with ⟨s, hs, hh⟩
  cases s with
  | equal u v =>
      exact False.elim (imp_ne_equal a b u v hs.symm)
  | arrow u v tail =>
      have hi := imp_injective hs
      have minor : R u v := realizes_equal (hi.1.symm ▸ ha)
      exact ⟨tail, hi.2, hh minor⟩

/-- Each exact frozen axiom denotes its corresponding equality-rule constructor. -/
theorem axiom_realizes (a b c : Nat) {f : Nat} (h : f ∈ axioms a b c) :
    Realizes (fun u v => Nonempty (Equation u v)) f := by
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst f
  · refine ⟨(.equal (comp 17 (pairCode 25 0)) 25), rfl, ?_⟩
    exact ⟨.row10⟩
  · refine ⟨(.equal (comp (comp a b) c) (comp a (comp b c))), rfl, ?_⟩
    exact ⟨.row0 a b c⟩
  · refine ⟨(.equal (comp a 25) a), rfl, ?_⟩
    exact ⟨.row1 a⟩
  · refine ⟨(.equal (comp 0 a) 0), rfl, ?_⟩
    exact ⟨.row2 a⟩
  · refine ⟨(.equal (comp 5 (pairCode a b)) a), rfl, ?_⟩
    exact ⟨.row3 a b⟩
  · refine ⟨(.equal (comp 9 (pairCode a b)) b), rfl, ?_⟩
    exact ⟨.row4 a b⟩
  · refine ⟨(.equal (comp (sumCode a b) (pairCode 0 25)) a), rfl, ?_⟩
    exact ⟨.row6 a b⟩
  · refine ⟨(.equal (comp (sumCode a b) (pairCode (comp 1 5) 9)) (comp 13 (pairCode (sumCode a b) b))), rfl, ?_⟩
    exact ⟨.row7 a b⟩
  · refine ⟨(.equal (comp 13 (pairCode 25 0)) 25), rfl, ?_⟩
    exact ⟨.row8⟩
  · refine ⟨(.equal (comp 13 (pairCode 5 (comp 1 9))) (comp 1 13)), rfl, ?_⟩
    exact ⟨.row9⟩
  · refine ⟨(.equal (comp 17 (pairCode 0 25)) 0), rfl, ?_⟩
    exact ⟨.row11⟩
  · refine ⟨(.equal (comp 17 (pairCode (comp 1 5) (comp 1 9))) 17), rfl, ?_⟩
    exact ⟨.row12⟩
  · refine ⟨(.equal (comp 21 0) (comp 1 0)), rfl, ?_⟩
    exact ⟨.row13⟩
  · refine ⟨(.equal (comp 21 1) (comp 13 (pairCode 21 21))), rfl, ?_⟩
    exact ⟨.row14⟩
  · refine ⟨(.arrow c a (.arrow c b (.equal a b))), rfl, ?_⟩
    change Nonempty (Equation c a) → Nonempty (Equation c b) → Nonempty (Equation a b)
    rintro ⟨d0⟩ ⟨d1⟩
    exact ⟨.row15 a b c d0 d1⟩
  · refine ⟨(.arrow a b (.equal (comp a c) (comp b c))), rfl, ?_⟩
    change Nonempty (Equation a b) → Nonempty (Equation (comp a c) (comp b c))
    rintro ⟨d0⟩
    exact ⟨.row16 a b c d0⟩
  · refine ⟨(.arrow a b (.equal (comp c a) (comp c b))), rfl, ?_⟩
    change Nonempty (Equation a b) → Nonempty (Equation (comp c a) (comp c b))
    rintro ⟨d0⟩
    exact ⟨.row17 a b c d0⟩
  · refine ⟨(.arrow (comp 5 a) (comp 5 b) (.arrow (comp 9 a) (comp 9 b) (.equal a b))), rfl, ?_⟩
    change Nonempty (Equation (comp 5 a) (comp 5 b)) → Nonempty (Equation (comp 9 a) (comp 9 b)) → Nonempty (Equation a b)
    rintro ⟨d0⟩ ⟨d1⟩
    exact ⟨.row18 a b d0 d1⟩
  · refine ⟨(.arrow (comp a (pairCode 0 25)) (comp b (pairCode 0 25)) (.arrow (comp a (pairCode (comp 1 5) 9)) (comp c (pairCode 5 (pairCode a 9))) (.arrow (comp c (pairCode 5 (pairCode b 9))) (comp b (pairCode (comp 1 5) 9)) (.equal a b)))), rfl, ?_⟩
    change Nonempty (Equation (comp a (pairCode 0 25)) (comp b (pairCode 0 25))) → Nonempty (Equation (comp a (pairCode (comp 1 5) 9)) (comp c (pairCode 5 (pairCode a 9)))) → Nonempty (Equation (comp c (pairCode 5 (pairCode b 9))) (comp b (pairCode (comp 1 5) 9))) → Nonempty (Equation a b)
    rintro ⟨d0⟩ ⟨d1⟩ ⟨d2⟩
    exact ⟨.row19 a b c d0 d1 d2⟩

/-- Induction on the actual bare AX/MP proof, including every partial application. -/
theorem bare_realizes {f : Nat} (d : Bare f) :
    Realizes (fun u v => Nonempty (Equation u v)) f := by
  induction d with
  | @«axiom» a b c f h => exact axiom_realizes a b c h
  | @mp a b da dm iha ihm => exact realizes_mp iha ihm

/-- Reinsert the retained axiom and all its MPs for each equality-rule firing. -/
def Equation.toBare : {a b : Nat} → Equation a b → Bare (eqCode a b)
  | _, _, .row10 =>
    Bare.axiom 0 0 0 (by
      unfold axioms
      exact List.Mem.head _)
  | _, _, .row0 a b c =>
    Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.head _))
  | _, _, .row1 a =>
    Bare.axiom a 0 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | _, _, .row2 a =>
    Bare.axiom a 0 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | _, _, .row3 a b =>
    Bare.axiom a b 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  | _, _, .row4 a b =>
    Bare.axiom a b 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  | _, _, .row6 a b =>
    Bare.axiom a b 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  | _, _, .row7 a b =>
    Bare.axiom a b 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
  | _, _, .row8 =>
    Bare.axiom 0 0 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  | _, _, .row9 =>
    Bare.axiom 0 0 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))
  | _, _, .row11 =>
    Bare.axiom 0 0 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))
  | _, _, .row12 =>
    Bare.axiom 0 0 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))
  | _, _, .row13 =>
    Bare.axiom 0 0 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))
  | _, _, .row14 =>
    Bare.axiom 0 0 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))
  | _, _, .row15 a b c h0 h1 =>
    Bare.mp (Equation.toBare h1) (Bare.mp (Equation.toBare h0) (Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))
  | _, _, .row16 a b c h0 =>
    Bare.mp (Equation.toBare h0) (Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))
  | _, _, .row17 a b c h0 =>
    Bare.mp (Equation.toBare h0) (Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))
  | _, _, .row18 a b h0 h1 =>
    Bare.mp (Equation.toBare h1) (Bare.mp (Equation.toBare h0) (Bare.axiom a b 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))
  | _, _, .row19 a b c h0 h1 h2 =>
    Bare.mp (Equation.toBare h2) (Bare.mp (Equation.toBare h1) (Bare.mp (Equation.toBare h0) (Bare.axiom a b c (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))

/-- Arbitrary bare equality proofs and finite equality-rule derivations coincide. -/
theorem bare_iff_equation (a b : Nat) :
    Nonempty (Bare (eqCode a b)) ↔ Nonempty (Equation a b) := by
  constructor
  · rintro ⟨d⟩
    exact realizes_equal (bare_realizes d)
  · rintro ⟨d⟩
    exact ⟨d.toBare⟩

end EFA303.Proof.HornRules
