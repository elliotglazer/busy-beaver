-- Adapted for the joint 147-state calculus, December 2026.
module

public import PAModel

/-! Soundness of the exact native calculus on irreflexive frames with the
    indicated first-order selection property. This does not require a
    separation principle for arbitrary external collections. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Native

def read (n : Nat) : FOFormula :=
  if _hc : n < 4 then (if n = 0 then .top else .bot) else
    let p := cUnpair ((n-4)/4)
    match (n-4)%4 with
    | 0 => .imp (read p.1) (read p.2)
    | 1 => .all p.2 (read p.1)
    | 2 => .not (.mem p.2 p.1)
    | _ => .bot
termination_by n
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

theorem read_zero : read 0 = .top := by rw [read]; rfl
theorem read_one : read 1 = .bot := by rw [read]; rfl

theorem read_I (a b : Nat) : read (cI a b) = .imp (read a) (read b) := by
  have hm : (cI a b - 4) % 4 = 0 := by unfold cI; omega
  have hd : (cI a b - 4) / 4 = cPair a b := by unfold cI; omega
  rw [read,dite_eq_right (Nat.not_lt_of_ge (four_le_cI _ _))]
  simp only [hm,hd,cUnpair_cPair]

theorem read_Q (x a : Nat) : read (cQ x a) = .all x (read a) := by
  have hm : (cQ x a - 4) % 4 = 1 := by unfold cQ; omega
  have hd : (cQ x a - 4) / 4 = cPair a x := by unfold cQ; omega
  rw [read,dite_eq_right (Nat.not_lt_of_ge (four_le_cQ _ _))]
  simp only [hm,hd,cUnpair_cPair]

theorem read_N (a b : Nat) : read (cN a b) = .not (.mem b a) := by
  have hm : (cN a b - 4) % 4 = 2 := by unfold cN cM; omega
  have hd : (cN a b - 4) / 4 = cPair a b := by unfold cN cM; omega
  rw [read,dite_eq_right (Nat.not_lt_of_ge (show 4 ≤ cN a b from four_le_cM _ _))]
  simp only [hm,hd,cUnpair_cPair]

theorem fresh (x : Nat) : (read x).freshVar ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [read]
    split
    · split <;> simp [FOFormula.freshVar]
    · rename_i hx
      have hl := cUnpair_dec_fst_lt hx
      have hr := cUnpair_dec_snd_lt hx
      have al := ih _ hl
      have ar := ih _ hr
      split
      · simp only [FOFormula.freshVar]; omega
      · simp only [FOFormula.freshVar]; omega
      · simp only [FOFormula.freshVar]; omega
      · exact Nat.zero_le _

structure Selects (M : Frame) : Prop where
  irr : ∀ u, ¬M.mem u u
  select : ∀ (u v : M.U) (i : Nat) (φ : FOFormula) (ρ : Nat → M.U),
    ∃ z, ∀ t, M.mem t z ↔ (M.mem t u ∨ t = v) ∧ M.sat (upd ρ i t) φ

variable {M : Frame}

theorem upd_id {α : Type} (ρ : Nat → α) (x : Nat) : upd ρ x (ρ x) = ρ := by
  funext j; by_cases e : j = x <;> simp [upd,e]

theorem own (x : Nat) (ρ : Nat → M.U) (v : M.U) :
    M.sat (upd ρ x v) (read x) ↔ M.sat ρ (read x) := by
  apply Frame.sat_agree
  intro i hi
  exact upd_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (fresh _)))

theorem validA16 (a d h : Nat) (ρ : Nat → M.U) : M.sat ρ (read (cAxA16 a d h)) := by
  simp only [cAxA16,read_Q,read_I,Frame.sat]
  intro g f
  apply Classical.byContradiction
  intro bad
  have yes (t u : M.U) : M.sat (upd (upd ρ h t) d u) (read a) := by
    apply g t u
    intro q
    specialize q (ρ h)
    by_cases e : d = h
    · subst d; rw [upd_twice,upd_twice,upd_id] at q
      exact (bad q).elim
    rw [upd_comm (upd ρ h t) e,upd_twice,upd_id] at q
    exact (bad ((own d _ _).mp q)).elim
  have here := yes (ρ h) (ρ d)
  rw [upd_id,upd_id] at here
  apply bad; apply f ?_ here
  intro t u v
  by_cases e : d = h
  · subst d; rw [upd_twice,upd_twice]
    have y := yes t v; rwa [upd_twice] at y
  rw [upd_comm (upd ρ h t) e,upd_twice]
  exact yes v u

theorem validA7 (a d h u : Nat) (ρ : Nat → M.U) : M.sat ρ (read (cAxA7 a d h u)) := by
  simp only [cAxA7,read_I,Frame.sat]
  intro f g _
  exact Classical.byContradiction (fun n => n (g (f (fun v => (n v).elim))))

theorem validG (sel : Selects M) (a d h : Nat) (had : a ≠ d) (hah : a ≠ h)
    (ρ : Nat → M.U) : M.sat ρ (read (cAxG a d h)) := by
  simp only [cAxG,cVMQ,cCoreQ,cMat,read_Q,read_I,read_N,
    FOFormula.not,Frame.sat]
  intro bad
  apply Classical.byContradiction; intro na
  have vm : (M.mem (ρ h) (ρ d) → False) →
      ∀ z, M.mem (upd ρ a z h) (upd ρ a z d) → False := by
    intro f z
    rw [upd_ne hah.symm,upd_ne had.symm]; exact f
  obtain ⟨z,hz⟩ := sel.select (ρ d) (ρ h) h (.not (.all a (read d))) ρ
  have upper (t : M.U)
      (all : ∀ b, M.sat (upd (upd (upd ρ a z) h t) a b) (read d)) :
      M.mem (upd (upd ρ a z) h t h) (upd (upd ρ a z) h t a) → False := by
    rw [upd_self,upd_ne hah,upd_self]
    intro e
    have hm := ((hz t).mp e).2
    apply hm
    intro b
    specialize all b
    rwa [upd_comm ρ hah,upd_twice] at all
  have point (t : M.U) (inRows : M.mem t (ρ d) ∨ t = ρ h) (nout : ¬M.mem t z) :
      ∀ b, M.sat (upd (upd (upd ρ a z) h t) a b) (read d) := by
    have all : M.sat (upd ρ h t) (.all a (read d)) :=
      Classical.byContradiction fun no => nout ((hz t).mpr ⟨inRows,no⟩)
    intro b
    rw [upd_comm ρ hah,upd_twice]
    exact all b
  -- Only the value at the output witness has to stay false. At each row
  -- the two matrix premises suffice even when changing h changes read a.
  apply na
  apply (own a ρ z).mp
  apply bad vm z
  · intro t left right
    have q : ∀ b, M.sat (upd (upd (upd ρ a z) h t) a b) (read d) := by
      apply Classical.byContradiction
      intro no
      apply no; apply left
      rw [upd_self,upd_ne hah,upd_self]
      intro nout
      by_cases e : d = h
      · subst d; rw [upd_self]; exact sel.irr _
      rw [upd_ne e,upd_ne had.symm]
      exact fun hin => no (point t (.inl hin) nout)
    apply right (upper t q)
    specialize q z
    rwa [upd_comm ρ hah,upd_twice,← upd_comm ρ hah] at q
  · rw [upd_ne hah.symm,upd_self]
    intro n b
    have p := point (ρ h) (.inr rfl) n b
    rwa [upd_comm ρ hah,upd_id] at p

theorem sound (sel : Selects M) {n : Nat} (d : CGB2Proof n) (ρ : Nat → M.U) :
    M.sat ρ (read n) := by
  induction d generalizing ρ with
  | ax0 => rw [read_zero]; exact fun h => h
  | axA16 a d h => exact validA16 a d h ρ
  | axA7 a d h u _ => exact validA7 a d h u ρ
  | axG a d h had hah => exact validG sel a d h had hah ρ
  | mp _ _ ih ik =>
    specialize ih ρ
    rw [read_I] at ih
    exact ih (ik ρ)
  | gen _ _ ih => rw [read_Q]; exact fun t => ih _

theorem consistent (sel : Selects M) : ¬ CGB2Inconsistent := by
  intro h
  have hp := sound sel h (fun _ => M.base)
  rw [read_one] at hp; exact hp

#print axioms validG
#print axioms sound
#print axioms consistent
end ConjectureMachines.Zf173.Logic.PAInterp.Native
