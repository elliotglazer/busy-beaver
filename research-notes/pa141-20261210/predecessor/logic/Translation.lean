-- Updated the heading and an unused binder name for the joint 147-state calculus, December 2026.
module
public import Controls
public import Legacy
/-! Translation of all PA152 raw codes to the Joint 147 calculus. Every old index
gets a private ordinary modal control and a separate self-activating name. -/
@[expose] public section
namespace ConjectureMachines.Zf173.Logic.Vault

def tr (x : Nat) : Nat :=
  if _h : x < 4 then if x = 0 then 0 else bot
  else
    let z := cUnpair ((x-4)/4)
    match (x-4)%4 with
    | 0 => cI (tr z.1) (tr z.2)
    | 1 => cQ (key z.2 (tr z.2)) (tr z.1)
    | 2 => cN (key z.1 (tr z.1)) (key z.2 (tr z.2))
    | _ => bot
termination_by x
decreasing_by
  all_goals first | exact cUnpair_dec_fst_lt (by assumption)
                  | exact cUnpair_dec_snd_lt (by assumption)
def lab (i : Nat) := key i (tr i)

theorem tr0 : tr 0 = 0 := by rw [tr]; rfl
theorem tr1 : tr 1 = bot := by rw [tr]; rfl

theorem trI (a b : Nat) : tr (cI a b) = cI (tr a) (tr b) := by
  have h : (cI a b - 4) % 4 = 0 := by unfold cI; omega
  have z : (cI a b - 4) / 4 = cPair a b := by unfold cI; omega
  rw [tr,dite_eq_right (Nat.not_lt_of_ge (four_le_cI _ _))]
  simp only [h,z,cUnpair_cPair]
theorem trQ (a b : Nat) : tr (cQ a b) = cQ (lab a) (tr b) := by
  have h : (cQ a b - 4) % 4 = 1 := by unfold cQ; omega
  have z : (cQ a b - 4) / 4 = cPair b a := by unfold cQ; omega
  rw [tr,dite_eq_right (Nat.not_lt_of_ge (four_le_cQ _ _))]
  simp only [h,z,cUnpair_cPair,lab]
theorem trM (a b : Nat) : tr (cM a b) = cN (lab a) (lab b) := by
  have h : (cM a b - 4) % 4 = 2 := by unfold cM; omega
  have z : (cM a b - 4) / 4 = cPair a b := by unfold cM; omega
  rw [tr,dite_eq_right (Nat.not_lt_of_ge (four_le_cM _ _))]
  simp only [h,z,cUnpair_cPair,lab]

theorem stableTr (i x : Nat) : Stable (ctrl i) (tr x) := by
  have sf : Stable (ctrl i) bot := fun hw _ b => (hw b).elim
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro w v hw r
    rw [tr]
    split
    · split
      · exact fun _ => v.ax .ax0
      · exact sf hw r
    · rename_i hx
      split
      · exact stableImp (ordinary _) (ih _ (cUnpair_dec_fst_lt hx)) (ih _ (cUnpair_dec_snd_lt hx)) hw r
      · exact stableBox (admKey _ _) (ih _ (cUnpair_dec_fst_lt hx)) hw r
      · exact stableAtom (keyNe _ _ _).symm (keyNe _ _ _).symm hw r
      · exact sf hw r

theorem diffLab {a b : Nat} (e : a ≠ b) : lab a ≠ lab b := fun h => e (keyInj h)
theorem admLab (a : Nat) : Admits (lab a) := admKey _ _
theorem stableFlag {a i : Nat} (e : a ≠ i) : Stable (ctrl a) (flag i) :=
  stableAtom (fun he => e (ctrl_inj he)) (ctrl_ne a)

theorem stableKeyFlag (a i : Nat) : Stable (lab a) (flag i) := by
  intro w v hw r x
  have step : ∀ u : World, Live u → u.val (flag a) → u.val (flag i) →
      u.val (cQ (lab a) (flag i)) := by
    intro u hu on h
    exact u.arrow.mp (guarded (keyNe a (tr a) (i+1)) (keyNe _ _ 0)
      (keyOff hu on (tr a))).1 h
  by_cases e : a = i
  · subst i; exact r (step w hw x x)
  obtain ⟨u,s,on⟩ := onFlag a hw
  have hu := ordinary _ hw s
  have y := step u hu on (stableFlag e hw s x)
  exact r (stableBox (admLab a) (stableFlag e) hu s.rev y)

theorem exchange (a h d : Nat) {w : World} (hw : Live w)
    (q : w.val (cQ (lab h) (cQ (lab a) (tr d)))) :
    w.val (cQ (lab a) (cQ (lab h) (tr d))) := by
  obtain ⟨u,s,on⟩ := onFlag a hw
  have hu := ordinary _ hw s
  have t := stableBox (admLab h) (stableBox (admLab a) (stableTr a d)) hw s q
  have p := interchange u (keyOff hu on (tr a)) t
  exact stableBox (admLab a) (stableBox (admLab h) (stableTr a d)) hu s.rev p

theorem phases {a d : Nat} (ad : a ≠ d) {x : Nat} {w : World} (hw : Live w)
    (g : ∀ u : World, Live u → u.val (flag a) → ¬u.val (flag d) → u.val (tr x)) :
    w.val (tr x) := by
  obtain ⟨v,r,h⟩ := onFlag a hw
  have hv := ordinary _ hw r
  obtain ⟨u,s,o⟩ := offFlag d hv
  have hu := ordinary _ hv s
  exact stableTr a x hv r.rev (stableTr d x hu s.rev (g u hu (stableFlag ad.symm hv s h) o))

#print axioms exchange
end ConjectureMachines.Zf173.Logic.Vault
