module
public import PA196.Arithmetic.Machine.Exact.PAHaltingFormula
@[expose] public section

/-! Proposed source-facing definitions only. The author has not frozen these
as final endpoints. No theorem in this file asserts the unfinished bridge. -/
namespace BusyBeaver196
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PA196.Arithmetic.Machine.Exact

/-- All total binary transition tables with 196 working states and one
halting control. Every transition writes one bit, moves one cell, and chooses
a working or halting control. Blank initial tape, working control 0. -/
abbrev Machine := WorkingState → Bool → Action

def allControls : List Control :=
  none :: (List.finRange 196).map some

def allActions : List Action :=
  [false, true].flatMap fun w =>
    [false, true].flatMap fun d =>
      allControls.map fun q => ⟨w, d, q⟩

def allRows : List (Bool → Action) :=
  allActions.flatMap fun zeroAction =>
    allActions.map fun oneAction =>
      fun b => if b then oneAction else zeroAction

def allAssignments : (n : Nat) → List (Fin n → Bool → Action)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 =>
    allRows.flatMap fun firstRow =>
      (allAssignments n).map fun tail => Fin.cases firstRow tail

def allMachines : List Machine := allAssignments 196

theorem mem_allControls (q : Control) : q ∈ allControls := by
  cases q with
  | none => simp [allControls]
  | some q => simp [allControls]

theorem mem_allActions (a : Action) : a ∈ allActions := by
  rcases a with ⟨w, d, q⟩
  apply List.mem_flatMap.mpr
  refine ⟨w, ?_, ?_⟩
  · cases w <;> simp
  apply List.mem_flatMap.mpr
  refine ⟨d, ?_, ?_⟩
  · cases d <;> simp
  exact List.mem_map.mpr ⟨q, mem_allControls q, rfl⟩

theorem mem_allRows (r : Bool → Action) : r ∈ allRows := by
  apply List.mem_flatMap.mpr
  refine ⟨r false, mem_allActions _, ?_⟩
  apply List.mem_map.mpr
  refine ⟨r true, mem_allActions _, ?_⟩
  funext b
  cases b <;> rfl

theorem mem_allAssignments (n : Nat) (m : Fin n → Bool → Action) :
    m ∈ allAssignments n := by
  induction n with
  | zero =>
    simp only [allAssignments, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨m 0, mem_allRows _, ?_⟩
    apply List.mem_map.mpr
    refine ⟨fun i => m i.succ, ih _, ?_⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem mem_allMachines (m : Machine) : m ∈ allMachines :=
  mem_allAssignments 196 m

/-- The pinned literal PA196 table, without a padding clause. -/
def literalMachine : Machine := row

def rowFormula (m : Machine) (src : WorkingState) (read : Bool) :
    ArithmeticSemisentence 6 :=
  let a := m src read
  if a.right then
    “q l r q' l' r'. q = ↑src.val ∧ q' = ↑(PA.StepFormula.controlCode a.next) ∧
      ∃ t, r = (1 + 1) * t + ↑read.toNat ∧
        l' = (1 + 1) * l + ↑a.write.toNat ∧ r' = t”
  else
    “q l r q' l' r'. q = ↑src.val ∧ q' = ↑(PA.StepFormula.controlCode a.next) ∧
      ∃ t u e, (e = 0 ∨ e = 1) ∧ l = (1 + 1) * u + e ∧
        r = (1 + 1) * t + ↑read.toNat ∧ l' = u ∧
        r' = (1 + 1) * ((1 + 1) * t + ↑a.write.toNat) + e”

def disjoin (m : Machine) : List (WorkingState × Bool) → ArithmeticSemisentence 6
  | [] => ⊥
  | (q,b) :: rs => rowFormula m q b ⋎ disjoin m rs

def stepFormula (m : Machine) : ArithmeticSemisentence 6 :=
  disjoin m PA.StepFormula.rows

/-- A genuine arithmetic trace of exactly n transitions, using the pinned
HFS sequence code and the same six-place row formula convention as PA196. -/
def traceFormula (m : Machine) : ArithmeticSemisentence 1 :=
  “n. ∃ qs ls rs,
    !nthDef 0 qs 0 ∧ !nthDef 0 ls 0 ∧ !nthDef 0 rs 0 ∧
    !nthDef 196 qs n ∧
    ∀ i < n, ∃ q l r q' l' r',
      !nthDef q qs i ∧ !nthDef l ls i ∧ !nthDef r rs i ∧
      !nthDef q' qs (i + 1) ∧ !nthDef l' ls (i + 1) ∧
      !nthDef r' rs (i + 1) ∧ !(stepFormula m) q l r q' l' r'”

def haltsSentence (m : Machine) : ArithmeticSentence :=
  “∃ n, !(traceFormula m) n”

def haltsWithinSentence (m : Machine) (k : Nat) : ArithmeticSentence :=
  “∃ n, n < ↑(k+1) ∧ !(traceFormula m) n”

/-- The conventional upper-bound assertion: every halting 196-state binary
machine halts within k transitions. The finite conjunction is never unfolded
to enumerate all tables during the proof. -/
def upperBoundSentence (k : Nat) : ArithmeticSentence :=
  List.conj' (fun m => haltsSentence m 🡒 haltsWithinSentence m k) allMachines

/-- Exact value of the step-count Busy Beaver function, taking zero as the
least possible bound. Positive values are least upper bounds. -/
def valueSentence : Nat → ArithmeticSentence
  | 0 => upperBoundSentence 0
  | k+1 => upperBoundSentence (k+1) ⋏ ∼upperBoundSentence k

end BusyBeaver196



