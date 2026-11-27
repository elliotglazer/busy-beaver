module
public import M6.Zip

/-! Generic finite-domain relabeling for literal partial binary machines.
The hypotheses describe a local table correspondence; this file proves no
candidate-specific simulation or consistency statement. Adapted from the
pinned PA196.Conjugacy and PA196.ConjugacyReverse arguments. -/
@[expose] public section
namespace ChampionLean.RootedRelabeling
open M6.Zip

/-- Change only the control state, preserving both complete tape lists. -/
def mapConf (label : Nat → Nat) (c : Conf) : Conf :=
  ⟨label c.q, c.l, c.r⟩

/-- Relabel the destination without changing the write bit or direction. -/
def mapAction (label : Nat → Nat) (a : Bool × Bool × Nat) : Bool × Bool × Nat :=
  (a.1, a.2.1, label a.2.2)

section
variable {D N : TMN} {label : Nat → Nat} {limit : Nat}
variable (hrows : ∀ q, q < limit → ∀ b,
  N (label q) b = (D q b).map (mapAction label))
variable (hnext : ∀ q b w d t, q < limit → D q b = some (w,d,t) → t < limit)

include hrows in
theorem step_map (c : Conf) (hq : c.q < limit) :
    step N (mapConf label c) = (step D c).map (mapConf label) := by
  rcases c with ⟨q,l,r⟩
  simp only [step, mapConf, hrows q hq]
  cases he : D q (r.headD false) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,d,t⟩
    cases d <;> rfl

include hnext in
theorem step_bounded {c c' : Conf} (hq : c.q < limit)
    (h : step D c = some c') : c'.q < limit := by
  unfold step at h
  cases he : D c.q (c.r.headD false) with
  | none => rw [he] at h; cases h
  | some a =>
    rcases a with ⟨w,d,t⟩
    have ht := hnext c.q (c.r.headD false) w d t hq he
    cases d <;> simp only [he, Option.some.injEq] at h <;> subst c' <;> exact ht

include hrows hnext in
theorem run_map (n : Nat) (c : Conf) (hq : c.q < limit) :
    run N n (mapConf label c) = (run D n c).map (mapConf label) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [run, step_map hrows c hq]
    cases he : step D c with
    | none => rfl
    | some c' => exact ih c' (step_bounded hnext hq he)

include hnext in
theorem run_bounded {n : Nat} {c c' : Conf} (hq : c.q < limit)
    (h : run D n c = some c') : c'.q < limit := by
  induction n generalizing c with
  | zero =>
    have hc : c = c' := Option.some.inj h
    subst c'
    exact hq
  | succ n ih =>
    simp only [run] at h
    cases he : step D c with
    | none => rw [he] at h; cases h
    | some x =>
      rw [he] at h
      exact ih (step_bounded hnext hq he) h

include hrows hnext in
/-- Exact finite-run correspondence preserves and reflects halting.
No injectivity or choice hypothesis is required. -/
theorem halts_map_iff (c : Conf) (hq : c.q < limit) :
    Halts N (mapConf label c) ↔ Halts D c := by
  constructor
  · rintro ⟨d,⟨n,hr⟩,hs⟩
    rw [run_map hrows hnext n c hq] at hr
    cases hc : run D n c with
    | none => rw [hc] at hr; cases hr
    | some e =>
      have he : mapConf label e = d := by
        rw [hc] at hr
        exact Option.some.inj hr
      subst d
      refine ⟨e,⟨n,hc⟩,?_⟩
      rw [step_map hrows e (run_bounded hnext hq hc)] at hs
      cases ht : step D e with
      | none => rfl
      | some f => rw [ht] at hs; cases hs
  · rintro ⟨c',⟨n,hr⟩,hs⟩
    refine ⟨mapConf label c',⟨n,?_⟩,?_⟩
    · rw [run_map hrows hnext n c hq,hr]
      rfl
    · rw [step_map hrows c' (run_bounded hnext hq hr),hs]
      rfl

end
end ChampionLean.RootedRelabeling
