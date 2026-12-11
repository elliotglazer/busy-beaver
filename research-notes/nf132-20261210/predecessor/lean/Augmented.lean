import Physical
namespace Wall

-- The flag is true precisely in the initial phase with no eighth block.
abbrev AState := Bool × State

def afirst : AState := (true,first)

def anext (g : Graph) (s : AState) : AState :=
  let d := g.node s.2.1
  if s.1 then
    if d.j.val < 7 then (true,next g s.2)
    else if d.b = false ∧ 0 < s.2.2 6 ∧ s.2.2 7 = 0 then
      (false,d.yes,upd s.2.2 6 false)
    else s
  else (false,next g s.2)

def awalk (g : Graph) : Nat → AState → AState
  | 0,s => s
  | k+1,s => awalk g k (anext g s)

def AHit (g : Graph) (s : AState) : Prop := ∃ n, (awalk g n s).2.1 = g.halt

theorem unflag (g : Graph) (s : State) (n : Nat) :
    awalk g n (false,s) = (false,walk g n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (next g s)

theorem fullHit (g : Graph) (s : State) :
    AHit g (false,s) ↔ Hit g s := by
  unfold AHit Hit
  simp only [unflag]

theorem hitStep {g : Graph} {a : AState} (h : a.2.1 ≠ g.halt) :
    AHit g a ↔ AHit g (anext g a) := by
  constructor
  · rintro ⟨n,e⟩
    cases n with
    | zero => exact (h e).elim
    | succ n => exact ⟨n,e⟩
  · rintro ⟨n,e⟩
    exact ⟨n+1,e⟩

theorem flagged {a b : State} (p : ShortPath a b) :
    AHit program (true,a) ↔ AHit program (true,b) := by
  obtain ⟨n,rfl,v⟩ := p
  induction n generalizing a with
  | zero => exact Iff.rfl
  | succ n ih =>
    obtain ⟨alive,sel⟩ := v 0 (Nat.zero_lt_succ n)
    change (program.node a.1).j.val < 7 at sel
    have e : anext program (true,a) = (true,next program a) := by
      simp only [anext,↓reduceIte,sel]
    rw [hitStep (g:=program) (a:=(true,a)) alive,e]
    exact ih (a:=next program a) (fun i h => v (i+1) (Nat.succ_lt_succ h))

theorem joinHit {s : State} (path : ShortPath first s) (pc : s.1 = 6)
    (hS : 0 < s.2 6) (hW : s.2 7 = 0) :
    AHit program afirst ↔ Hit program (7,upd s.2 6 false) := by
  have alive : s.1 ≠ program.halt := by rw [pc]; decide +kernel
  have e : anext program (true,s) = (false,7,upd s.2 6 false) := by
    obtain ⟨_,_,y,j,b⟩ := emptySite
    simp only [anext,pc,↓reduceIte,y,j,b,hW,hS,and_self]
    rfl
  rw [afirst,flagged path,hitStep (g:=program) (a:=(true,s)) alive,e]
  exact fullHit _ _

theorem augmented133 {s : State} (path : ShortPath first s) (pc : s.1 = 6)
    (hS : 0 < s.2 6) (hW : s.2 7 = 0) :
    (∃ t : Nat, (Boot.run t blank).q = 133) ↔ AHit program afirst :=
  (physical133 path pc hS hW).trans (joinHit path pc hS hW).symm
#print axioms joinHit
#print axioms augmented133
end Wall
