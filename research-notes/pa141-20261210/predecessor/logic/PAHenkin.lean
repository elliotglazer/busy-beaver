module

public import OneND

/-!
# Henkin completion for the FOLCore deduction system

This is a classical, external consistency argument. All parameters are ordinary
variable names. Every formula is revisited at arbitrarily high stages. A rejected
universal receives a counterexample at a new name above the stage index.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp

open FOFormula ND
open scoped Classical

variable {Ax : FOFormula → Prop} {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula}

/-- Shadowing of x does not prevent equality transfer. Only capture of y matters. -/
theorem eq_move (φ : FOFormula) (hy : φ.hasBound y = false) :
    ND Ax Γ (.imp (.eq x y) (.iff φ (φ.subst x y))) := by
  induction φ generalizing Γ with
  | bot | eq | mem => exact eqSubstIff _ rfl hy
  | imp A B ih ik =>
    rw [hasBound, Bool.or_eq_false_iff] at hy
    exact .impI (impCongr (.impE (weaken1 (ih hy.1)) hyp0) (.impE (weaken1 (ik hy.2)) hyp0))
  | all z A ih =>
    rw [FOFormula.subst]
    by_cases h : z = x
    · rw [ite_eq_left h]; exact .impI (iffRefl _)
    rw [ite_eq_right h]
    rw [hasBound, Bool.or_eq_false_iff, natEq_eq_false] at hy
    have step : ND Ax [] (.imp (.eq x y) (.iff A (A.subst x y))) := by
      exact @ih [] hy.2
    refine weakenNil (.impI (allCongr (allI_free ?_ (.impE (weaken1 step) hyp0))))
    intro θ hθ; rw [List.mem_singleton] at hθ; subst θ
    exact Two.free_eq h hy.1.symm

theorem inst_any (x y : Nat) (φ : FOFormula) (hb : φ.hasBound y = false) :
    ND Ax Γ (.imp (.all x φ) (φ.subst x y)) := by
  by_cases h : x = y
  · subst y; rw [subst_self]; exact .impI (allE_same_any hyp0)
  refine weakenNil (.impI (exE_free ?_ (hasFree_subst_self_false h φ) (b7 x y) ?_))
  · intro θ hθ; rw [List.mem_singleton] at hθ; subst θ; exact Two.free_all_self _ _
  exact .impE (iffEL (.impE (eq_move _ hb) hyp0)) (allE_same_any hyp1)

theorem rename_back (x y : Nat) (φ : FOFormula) (hxy : x ≠ y) (hu : φ.usesVar y = false) :
    ND Ax Γ (.imp (.all y (φ.subst x y)) (.all x φ)) := by
  refine weakenNil (.impI (allI_free ?_ (exE_free ?_ (hasFree_eq_false_of_usesVar hu) (b7 y x) ?_)))
  · intro θ hθ; rw [List.mem_singleton] at hθ; subst θ; exact Two.free_all _ (hasFree_subst_self_false hxy φ)
  · intro θ hθ; rw [List.mem_singleton] at hθ; subst θ; exact Two.free_all_self _ _
  exact .impE (iffER (.impE (eq_move _ (hasBound_eq_false_of_usesVar hu)) (eqSymm hyp0)))
    (allE_same_any hyp1)

def encode : FOFormula → Nat
  | .bot => 0
  | .eq a b => cE a b
  | .mem a b => cM a b
  | .imp A B => cI (encode A) (encode B)
  | .all z A => cQ z (encode A)

def decode (n : Nat) : FOFormula :=
  if _hc : n < 4 then .bot else
    let p := cUnpair ((n-4)/4)
    match (n-4)%4 with
    | 0 => .imp (decode p.1) (decode p.2)
    | 1 => .all p.2 (decode p.1)
    | 2 => .mem p.1 p.2
    | _ => .eq p.1 p.2
termination_by n
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

theorem decode_encode (φ : FOFormula) : decode (encode φ) = φ := by
  induction φ with
  | bot => rw [encode, decode, dite_eq_left (by decide)]
  | eq a b =>
    have hl := four_le_cE a b
    have hm : (cE a b - 4) % 4 = 3 := by unfold cE; omega
    have hd : (cE a b - 4) / 4 = cPair a b := by unfold cE; omega
    rw [encode, decode, dite_eq_right (Nat.not_lt_of_ge hl)]; simp [hd,hm]
  | mem a b =>
    have hl := four_le_cM a b
    have hm : (cM a b - 4) % 4 = 2 := by unfold cM; omega
    have hd : (cM a b - 4) / 4 = cPair a b := by unfold cM; omega
    rw [encode, decode, dite_eq_right (Nat.not_lt_of_ge hl)]; simp [hd,hm]
  | imp A B ih ik =>
    have hl := four_le_cI (encode A) (encode B)
    have hm : (cI (encode A) (encode B) - 4) % 4 = 0 := by unfold cI; omega
    have hd : (cI (encode A) (encode B) - 4) / 4 = cPair (encode A) (encode B) := by unfold cI; omega
    rw [encode, decode, dite_eq_right (Nat.not_lt_of_ge hl)]; simp [hd,hm,ih,ik]
  | all z A ih =>
    have hl := four_le_cQ z (encode A)
    have hm : (cQ z (encode A) - 4) % 4 = 1 := by unfold cQ; omega
    have hd : (cQ z (encode A) - 4) / 4 = cPair (encode A) z := by unfold cQ; omega
    rw [encode, decode, dite_eq_right (Nat.not_lt_of_ge hl)]; simp [hd,hm,ih]

def ask (n : Nat) : FOFormula := decode (cUnpair n).1

theorem ask_large (φ : FOFormula) (B : Nat) : ∃ n ≥ B, ask n = φ :=
  ⟨cPair (encode φ) B, right_le_cPair _ _, by rw [ask, cUnpair_cPair]; exact decode_encode _⟩

def Cons (Ax : FOFormula → Prop) (Γ : List FOFormula) : Prop := ¬ND Ax Γ .bot

theorem cons_neg (h : ¬ ND Ax Γ φ) : Cons Ax (.not φ :: Γ) := fun d => h (byContra d)

def spare (n : Nat) (Γ : List FOFormula) (x : Nat) (φ : FOFormula) :=
  n + freshVarList Γ + x + φ.freshVar + 1

def witnessExt (n : Nat) (Γ : List FOFormula) : FOFormula → List FOFormula
  | .all x φ => .not (φ.subst x (spare n Γ x φ)) :: Γ
  | _ => Γ

theorem witness_mem (n : Nat) (Γ : List FOFormula) (A : FOFormula) (h : ψ ∈ Γ) :
    ψ ∈ witnessExt n Γ A := by
  cases A <;> first | exact h | exact List.Mem.tail _ h

theorem witness_cons (n : Nat) (h : Cons Ax Γ) (hm : .not φ ∈ Γ) :
    Cons Ax (witnessExt n Γ φ) := by
  cases φ with
  | bot | eq | mem | imp => exact h
  | all x φ =>
    let y := spare n Γ x φ
    have hu : φ.usesVar y = false := usesVar_of_ge_freshVar _ (by unfold y spare; omega)
    have hΓ := usesVar_mem_of_ge_freshVarList (Γ := Γ) (v := y) (by unfold y spare; omega)
    have hxy : x ≠ y := by unfold y spare; omega
    intro d
    have di : ND Ax Γ (φ.subst x y) := byContra d
    exact h (notE (.hyp hm) (.impE (rename_back x y φ hxy hu) (.allI hΓ di)))

noncomputable def extend (Ax : FOFormula → Prop) (n : Nat) (Γ : List FOFormula) (A : FOFormula) :=
  if ND Ax Γ A then Γ else witnessExt n (.not A :: Γ) A

noncomputable def stage (Ax : FOFormula → Prop) : Nat → List FOFormula
  | 0 => []
  | n+1 => extend Ax n (stage Ax n) (ask n)

theorem stage_cons (h : Cons Ax []) (n : Nat) : Cons Ax (stage Ax n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [stage, extend]
    split
    · exact ih
    · exact witness_cons n (cons_neg (by assumption)) (List.Mem.head _)

theorem stage_step (n : Nat) (h : φ ∈ stage Ax n) : φ ∈ stage Ax (n+1) := by
  rw [stage, extend]
  split
  · exact h
  · exact witness_mem n _ _ (List.Mem.tail _ h)

theorem stage_mono {n m : Nat} (e : n ≤ m) (h : φ ∈ stage Ax n) : φ ∈ stage Ax m := by
  induction e with
  | refl => exact h
  | step _ ih => exact stage_step _ ih

def T (Ax : FOFormula → Prop) (φ : FOFormula) := ∃ n, ND Ax (stage Ax n) φ

theorem T.of_nd (d : ND Ax [] φ) : T Ax φ := ⟨0,d⟩

theorem T.mp (f : T Ax (.imp φ ψ)) (d : T Ax φ) : T Ax ψ := by
  obtain ⟨i,hi⟩ := f; obtain ⟨j,hj⟩ := d
  exact ⟨max i j, .impE (.weaken (fun _ hx => stage_mono (Nat.le_max_left _ _) hx) hi)
    (.weaken (fun _ hx => stage_mono (Nat.le_max_right _ _) hx) hj)⟩

theorem T.complete (Ax : FOFormula → Prop) (φ : FOFormula) : T Ax φ ∨ T Ax (.not φ) := by
  obtain ⟨n,_,h⟩ := ask_large φ 0
  by_cases d : ND Ax (stage Ax n) φ
  · exact .inl ⟨n,d⟩
  · right; refine ⟨n+1,.hyp ?_⟩
    rw [stage,h,extend,ite_eq_right d]
    exact witness_mem n _ _ (List.Mem.head _)

theorem T.false_of_bot (hc : Cons Ax []) (d : T Ax .bot) : False := by
  obtain ⟨n,hn⟩ := d; exact stage_cons hc n hn

theorem T.neg (hc : Cons Ax []) : T Ax (.not φ) ↔ ¬T Ax φ :=
  ⟨fun hn h => (hn.mp h).false_of_bot hc, fun h => (complete Ax φ).resolve_left h⟩

theorem T.imp_iff : T Ax (.imp φ ψ) ↔ (T Ax φ → T Ax ψ) := by
  refine ⟨mp, fun f => ?_⟩
  rcases complete Ax φ with h | h
  · obtain ⟨n,hn⟩ := f h; exact ⟨n,.impI (weaken1 hn)⟩
  obtain ⟨n,hn⟩ := h
  exact ⟨n,.impI (ND.absurd hyp0 (weaken1 hn))⟩

theorem T.counter (d : ¬T Ax (.all x φ)) (B : Nat) :
    ∃ y ≥ B, T Ax (.not (φ.subst x y)) := by
  obtain ⟨n,hn,he⟩ := ask_large (.all x φ) B
  have hd : ¬ND Ax (stage Ax n) (.all x φ) := fun k => d ⟨n,k⟩
  refine ⟨spare n (.not (.all x φ) :: stage Ax n) x φ, by unfold spare; omega, n+1, .hyp ?_⟩
  rw [stage,he,extend,ite_eq_right hd]
  exact List.Mem.head _

#print axioms inst_any
#print axioms stage_cons
#print axioms T.counter
end ConjectureMachines.Zf173.Logic.PAInterp
