module
public import GenericTrace
@[expose] public section

/-! Exact-length equivalence between two-stack runs and bi-infinite tapes,
for every 196-state table. Reuses the pinned, table-independent tape relation. -/
namespace BusyBeaver196.Tape
open PA196.Arithmetic.Machine.Exact
open PA.NatTape (Rel Represents advance advance_represents represents_read blank_rel)

def step (m : Machine) (c : Configuration) : Option Configuration :=
  match c.control with
  | none => none
  | some q =>
    let a := m q (c.tape c.head)
    some ⟨a.next,c.head + (if a.right then 1 else -1),writeTape c.tape c.head a.write⟩

def run (m : Machine) : Nat → Configuration → Option Configuration
  | 0,c => some c
  | n+1,c => (step m c).bind (run m n)

def haltsAt (m : Machine) (n : Nat) : Prop :=
  ∃ c, run m n blank = some c ∧ c.control = halt

theorem step_simulates (m : Machine) {s s' : PA.NatTape.Configuration} {c : PA196.Arithmetic.Machine.Exact.Configuration}
    (hr : Rel s c) (hs : Standard.step m s = some s') :
    ∃ c', step m c = some c' ∧ Rel s' c' := by
  cases hq : s.control with
  | none => simp [Standard.step, hq] at hs
  | some q =>
    simp only [Standard.step, hq, Option.map_some, Option.some.injEq] at hs
    subst s'
    let a := m q (s.right.testBit 0)
    refine ⟨⟨a.next, c.head + (if a.right then 1 else -1),
      writeTape c.tape c.head a.write⟩, ?_, ?_⟩
    · simp [step, ← hr.1, hq, represents_read hr.2, a]
    · constructor
      · simp [advance, a]; split <;> rfl
      · exact advance_represents s hr.2 a

theorem step_reflects (m : Machine) {s : PA.NatTape.Configuration} {c c' : PA196.Arithmetic.Machine.Exact.Configuration}
    (hr : Rel s c) (hc : step m c = some c') :
    ∃ s', Standard.step m s = some s' ∧ Rel s' c' := by
  cases hq : s.control with
  | none => simp [step, ← hr.1, hq] at hc
  | some q =>
    let s' := advance (m q (s.right.testBit 0)) s
    have hs : Standard.step m s = some s' := by simp [Standard.step, hq, s']
    obtain ⟨c'', he, hr'⟩ := step_simulates m hr hs
    have hc' : c'' = c' := Option.some.inj (he.symm.trans hc)
    exact ⟨s', hs, hc' ▸ hr'⟩

theorem run_simulates (m : Machine) {s s' : PA.NatTape.Configuration} {c : PA196.Arithmetic.Machine.Exact.Configuration}
    (n : Nat) (hr : Rel s c) (hs : Standard.run m n s = some s') :
    ∃ c', run m n c = some c' ∧ Rel s' c' := by
  induction n generalizing s c with
  | zero =>
    simp only [Standard.run, Option.some.injEq] at hs
    subst s'
    exact ⟨c, rfl, hr⟩
  | succ n ih =>
    cases hstep : Standard.step m s with
    | none => simp [Standard.run, hstep] at hs
    | some s1 =>
      have hs1 : Standard.run m n s1 = some s' := by simpa [Standard.run, hstep] using hs
      obtain ⟨c1, hc1, hr1⟩ := step_simulates m hr hstep
      obtain ⟨c', hc', hr'⟩ := ih hr1 hs1
      exact ⟨c', by simpa [run, hc1] using hc', hr'⟩

theorem run_reflects (m : Machine) {s : PA.NatTape.Configuration} {c c' : PA196.Arithmetic.Machine.Exact.Configuration}
    (n : Nat) (hr : Rel s c) (hc : run m n c = some c') :
    ∃ s', Standard.run m n s = some s' ∧ Rel s' c' := by
  induction n generalizing s c with
  | zero =>
    simp only [run, Option.some.injEq] at hc
    subst c'
    exact ⟨s, rfl, hr⟩
  | succ n ih =>
    cases hstep : step m c with
    | none => simp [run, hstep] at hc
    | some c1 =>
      have hc1 : run m n c1 = some c' := by simpa [run, hstep] using hc
      obtain ⟨s1, hs1, hr1⟩ := step_reflects m hr hstep
      obtain ⟨s', hs', hr'⟩ := ih hr1 hc1
      exact ⟨s', by simpa [Standard.run, hs1] using hs', hr'⟩

theorem haltsAt_iff (m : Machine) (n : Nat) : Standard.haltsAt m n ↔ haltsAt m n := by
  constructor
  · rintro ⟨s,hs,hh⟩
    obtain ⟨c,hc,hr⟩ := run_simulates m n blank_rel hs
    exact ⟨c,hc,hr.1.symm.trans hh⟩
  · rintro ⟨c,hc,hh⟩
    obtain ⟨s,hs,hr⟩ := run_reflects m n blank_rel hc
    exact ⟨s,hs,hr.1.trans hh⟩

end BusyBeaver196.Tape
