module

public import PAHenkin

/-! Term model for FOLCore.ND. The extension to all assignments is important since
    open instances of the separation scheme carry arbitrary parameters. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp
open FOFormula ND

structure Frame where
  U : Type
  base : U
  mem : U → U → Prop

def upd {D : Type} (ρ : Nat → D) (i : Nat) (d : D) (j : Nat) : D :=
  if j = i then d else ρ j

@[simp] theorem upd_self {D : Type} (ρ : Nat → D) (i : Nat) (d : D) : upd ρ i d i = d := by
  simp [upd]

theorem upd_ne {D : Type} {ρ : Nat → D} {i j : Nat} {d : D} (h : j ≠ i) :
    upd ρ i d j = ρ j := ite_eq_right h

theorem upd_twice {D : Type} (ρ : Nat → D) (i : Nat) (d e : D) :
    upd (upd ρ i d) i e = upd ρ i e := by
  funext j; by_cases h : j = i <;> simp [upd,h]

theorem upd_comm {D : Type} (ρ : Nat → D) {i j : Nat} (h : i ≠ j) (d e : D) :
    upd (upd ρ i d) j e = upd (upd ρ j e) i d := by
  funext k; by_cases hk : k = i
  · subst k; simp [upd,h]
  simp [upd,hk]

namespace Frame

variable (M : Frame)

def sat (ρ : Nat → M.U) : FOFormula → Prop
  | .bot => False
  | .eq x y => ρ x = ρ y
  | .mem x y => M.mem (ρ x) (ρ y)
  | .imp φ ψ => sat ρ φ → sat ρ ψ
  | .all x φ => ∀ d : M.U, sat (upd ρ x d) φ

theorem sat_agree {ρ σ : Nat → M.U} (φ : FOFormula)
    (h : ∀ i < φ.freshVar, ρ i = σ i) : M.sat ρ φ ↔ M.sat σ φ := by
  induction φ generalizing ρ σ with
  | bot => exact Iff.rfl
  | eq x y =>
    rw [freshVar] at h
    rw [sat, sat, h x (by omega), h y (by omega)]
  | mem x y =>
    rw [freshVar] at h
    rw [sat, sat, h x (by omega), h y (by omega)]
  | imp A B ih ik =>
    rw [freshVar] at h
    exact imp_congr (ih (fun i hi => h i (by omega))) (ik (fun i hi => h i (by omega)))
  | all x φ ih =>
    rw [freshVar] at h
    rw [sat, sat]
    refine forall_congr' (fun d => ih (fun i hi => ?_))
    by_cases e : i = x
    · subst i; simp
    rw [upd_ne e, upd_ne e]; exact h i (by omega)

theorem sat_subst {x y : Nat} (ρ : Nat → M.U) (φ : FOFormula) (hy : φ.hasBound y = false) :
    M.sat ρ (φ.subst x y) ↔ M.sat (upd ρ x (ρ y)) φ := by
  induction φ generalizing ρ with
  | bot => exact Iff.rfl
  | eq a b =>
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [FOFormula.subst, sat, upd, ha, hb]
  | mem a b =>
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [FOFormula.subst, sat, upd, ha, hb]
  | imp A B ih ik =>
    rw [hasBound, Bool.or_eq_false_iff] at hy
    exact imp_congr (ih ρ hy.1) (ik ρ hy.2)
  | all z A ih =>
    rw [hasBound, Bool.or_eq_false_iff, natEq_eq_false] at hy
    by_cases h : z = x
    · subst z; simp only [FOFormula.subst, ite_true, sat, upd_twice]
    rw [FOFormula.subst, ite_eq_right h, sat, sat]
    refine forall_congr' (fun d => ?_)
    rw [ih _ hy.2, upd_ne hy.1, upd_comm ρ h]

theorem sat_neg (ρ : Nat → M.U) (φ : FOFormula) : M.sat ρ (.not φ) ↔ ¬M.sat ρ φ := Iff.rfl

theorem sat_and (ρ : Nat → M.U) (φ ψ : FOFormula) :
    M.sat ρ (.and φ ψ) ↔ M.sat ρ φ ∧ M.sat ρ ψ := by
  rw [FOFormula.and, sat_neg, sat, sat_neg]
  exact ⟨fun h => ⟨Classical.byContradiction (fun k => h (fun a => (k a).elim)),
    Classical.byContradiction (fun k => h (fun _ => k))⟩, fun h f => f h.1 h.2⟩

theorem sat_or (ρ : Nat → M.U) (φ ψ : FOFormula) :
    M.sat ρ (.or φ ψ) ↔ M.sat ρ φ ∨ M.sat ρ ψ := by
  rw [FOFormula.or, sat, sat_neg]
  constructor
  · intro h; by_cases hp : M.sat ρ φ
    · exact Or.inl hp
    exact Or.inr (h hp)
  · intro h hn; exact h.resolve_left hn

theorem sat_iff (ρ : Nat → M.U) (φ ψ : FOFormula) :
    M.sat ρ (.iff φ ψ) ↔ (M.sat ρ φ ↔ M.sat ρ ψ) := by
  rw [FOFormula.iff, sat_and, sat, sat]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩

theorem sat_ex (ρ : Nat → M.U) (i : Nat) (φ : FOFormula) :
    M.sat ρ (.ex i φ) ↔ ∃ d : M.U, M.sat (upd ρ i d) φ := by
  change (¬ ∀ d : M.U, ¬ M.sat (upd ρ i d) φ) ↔ _
  exact ⟨fun h => Classical.byContradiction (fun k => h (fun d hd => k ⟨d,hd⟩)),
    fun ⟨d,hd⟩ h => h d hd⟩

end Frame

variable {Ax : FOFormula → Prop}

def esetoid (Ax : FOFormula → Prop) : Setoid Nat where
  r x y := T Ax (.eq x y)
  iseqv := by
    constructor
    · intro x; exact T.of_nd (.eqRefl x)
    · intro x y h; exact T.mp (T.of_nd (.impI (eqSymm hyp0))) h
    · intro x y z h k
      exact T.mp (T.mp (T.of_nd (.impI (.impI (eqTrans' hyp1 hyp0)))) h) k

abbrev Carrier (Ax : FOFormula → Prop) := Quotient (esetoid Ax)
def name (Ax : FOFormula → Prop) (i : Nat) : Carrier Ax := Quotient.mk _ i

theorem name_eq {a b : Nat} : name Ax a = name Ax b ↔ T Ax (.eq a b) :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

def relation (Ax : FOFormula → Prop) (a b : Carrier Ax) : Prop :=
  Quotient.liftOn₂ a b (fun x y => T Ax (.mem x y)) (by
    intro x y u v hx hy
    apply propext
    have f : ∀ {i j k l : Nat}, T Ax (.eq i k) → T Ax (.eq j l) →
        T Ax (.mem i j) → T Ax (.mem k l) := by
      intro i j k l hi hj h
      exact ((T.of_nd (.eqMemR j l k)).mp hj).mp (((T.of_nd (.eqMemL i k j)).mp hi).mp h)
    exact ⟨f hx hy, f ((esetoid Ax).symm hx) ((esetoid Ax).symm hy)⟩)

abbrev frame (Ax : FOFormula → Prop) : Frame := ⟨Carrier Ax, name Ax 0, relation Ax⟩

theorem name_large (hc : Cons Ax []) (a : Carrier Ax) (B : Nat) :
    ∃ i ≥ B, name Ax i = a := by
  refine Quotient.inductionOn a (fun k => ?_)
  have h : T Ax (.ex (k+1) (.eq (k+1) k)) := T.of_nd (b7 _ _)
  obtain ⟨i,hi,hn⟩ := T.counter ((T.neg hc).mp h) B
  have he : T Ax (((FOFormula.eq (k+1) k).subst (k+1) i)) :=
    (T.of_nd .dne).mp (by exact hn)
  simp only [FOFormula.subst, ite_true, ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self k))] at he
  exact ⟨i,hi,name_eq.mpr he⟩

def weight : FOFormula → Nat
  | .bot | .eq _ _ | .mem _ _ => 0
  | .imp A B => weight A + weight B + 1
  | .all _ A => weight A + 1

theorem weight_subst (φ : FOFormula) (x y : Nat) : weight (φ.subst x y) = weight φ := by
  induction φ with
  | bot | eq | mem => rfl
  | imp _ _ ih ik => simp only [FOFormula.subst, weight, ih, ik]
  | all z φ ih =>
    by_cases h : z = x
    · rw [FOFormula.subst, ite_eq_left h]
    rw [FOFormula.subst, ite_eq_right h, weight, weight, ih]

theorem truth (hc : Cons Ax []) (φ : FOFormula) : T Ax φ ↔ (frame Ax).sat (name Ax) φ := by
  match φ with
  | .bot => exact ⟨T.false_of_bot hc, fun h => False.elim h⟩
  | .eq _ _ => exact name_eq.symm
  | .mem _ _ => exact Iff.rfl
  | .imp A B =>
    rw [T.imp_iff, Frame.sat]
    exact imp_congr (truth hc A) (truth hc B)
  | .all x A =>
    rw [Frame.sat]
    constructor
    · intro h a
      obtain ⟨y,hy,he⟩ := name_large hc a A.freshVar
      have hb : A.hasBound y = false := hasBound_eq_false_of_usesVar (usesVar_of_ge_freshVar _ hy)
      have hi := (truth hc (A.subst x y)).mp ((T.of_nd (inst_any x y A hb)).mp h)
      rw [Frame.sat_subst _ _ _ hb, he] at hi
      exact hi
    · intro h
      apply Classical.byContradiction; intro hn
      obtain ⟨y,hy,hc'⟩ := T.counter hn A.freshVar
      have hb : A.hasBound y = false := hasBound_eq_false_of_usesVar (usesVar_of_ge_freshVar _ hy)
      exact (T.neg hc).mp hc' ((truth hc (A.subst x y)).mpr
        (((frame Ax).sat_subst (name Ax) A hb).mpr (h (name Ax y))))
termination_by weight φ
decreasing_by all_goals simp only [weight, weight_subst]; omega

theorem finite_truth (hc : Cons Ax []) (n : Nat) (ρ : Nat → (frame Ax).U)
    (hρ : ∀ i ≥ n, ρ i = name Ax i) (φ : FOFormula) (d : ND Ax [] φ) : (frame Ax).sat ρ φ := by
  induction n generalizing ρ φ with
  | zero =>
    have e : ρ = name Ax := funext (fun i => hρ i (Nat.zero_le i))
    rw [e]; exact (truth hc _).mp (T.of_nd d)
  | succ n ih =>
    let σ := upd ρ n (name Ax n)
    have hs : ∀ i ≥ n, σ i = name Ax i := by
      intro i hi; by_cases h : i = n
      · subst i; exact upd_self _ _ _
      exact (upd_ne h).trans (hρ _ (by omega))
    have h := ih σ hs (.all n φ) (.allI (fun _ hm => nomatch hm) d)
    rw [Frame.sat] at h
    have he : upd σ n (ρ n) = ρ := by
      unfold σ; rw [upd_twice]; funext i; by_cases e : i = n <;> simp [upd,e]
    exact he ▸ h (ρ n)

theorem valid (hc : Cons Ax []) (ρ : Nat → (frame Ax).U) (φ : FOFormula) (d : ND Ax [] φ) :
    (frame Ax).sat ρ φ := by
  let σ (i : Nat) := if i < φ.freshVar then ρ i else name Ax i
  have hs : ∀ i ≥ φ.freshVar, σ i = name Ax i := fun i hi => ite_eq_right (Nat.not_lt_of_ge hi)
  exact ((frame Ax).sat_agree φ (ρ := σ) (σ := ρ) (fun i hi => ite_eq_left hi)).mp
    (finite_truth hc _ σ hs φ d)

#print axioms truth
#print axioms valid
end ConjectureMachines.Zf173.Logic.PAInterp
