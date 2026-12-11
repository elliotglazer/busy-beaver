module

public import HContext

/-! A Henkin extension starting from any consistent finite list of assumptions.
    All unbounded searches and semantic choices are external and classical. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Hilb
open scoped Classical

def et : Expr → FOFormula
  | .zero => .bot
  | .var x => .eq x 0
  | .succ t => .all 1 (et t)
  | .add t u => .imp (et t) (et u)
  | .mul t u => .all 0 (.imp (et t) (et u))

def dt : FOFormula → Expr
  | .eq x _ => .var x
  | .all 0 (.imp t u) => .mul (dt t) (dt u)
  | .all (_+1) t => .succ (dt t)
  | .imp t u => .add (dt t) (dt u)
  | _ => .zero

theorem dt_et (t : Expr) : dt (et t) = t := by
  induction t with
  | zero | var => rfl
  | succ _ ih => rw [et,dt,ih]
  | add _ _ ih ik | mul _ _ ih ik => rw [et,dt,ih,ik]

def ef : Formula → FOFormula
  | .bot => .bot
  | .eq a b => .all 0 (.imp (et a) (et b))
  | .imp p q => .imp (ef p) (ef q)
  | .all x p => .all (x+1) (ef p)

def df : FOFormula → Formula
  | .all 0 (.imp t u) => .eq (dt t) (dt u)
  | .all (x+1) p => .all x (df p)
  | .imp p q => .imp (df p) (df q)
  | _ => .bot

theorem df_ef (p : Formula) : df (ef p) = p := by
  induction p with
  | bot => rfl
  | eq => rw [ef,df,dt_et,dt_et]
  | imp _ _ ih ik => rw [ef,df,ih,ik]
  | all _ _ ih => rw [ef,df,ih]

def question (n : Nat) := df (ask n)

theorem unbounded (p : Formula) (B : Nat) : ∃ n ≥ B, question n = p := by
  obtain ⟨n,hn,e⟩ := ask_large (ef p) B
  exact ⟨n,hn,by rw [question,e,df_ef]⟩

variable {Γ Δ : List Formula} {p q : Formula} {x : Nat}

def Cons (Γ : List Formula) := ¬ D Γ .bot

theorem neg_cons (h : ¬ D Γ p) : Cons (neg p :: Γ) := fun d => h d.byContra

def fresh (n : Nat) (Γ : List Formula) (x : Nat) (p : Formula) := n + lw Γ + x + fw p + 1

def witness (n : Nat) (Γ : List Formula) : Formula → List Formula
  | .all x p => neg (p.inst x (.var (fresh n Γ x p))) :: Γ
  | _ => Γ

theorem witness_mem (n : Nat) (Γ : List Formula) (p : Formula) (h : q ∈ Γ) :
    q ∈ witness n Γ p := by
  cases p <;> first | exact h | exact List.Mem.tail _ h

theorem witness_cons (n : Nat) (h : Cons Γ) (hm : neg p ∈ Γ) : Cons (witness n Γ p) := by
  cases p with
  | bot | eq | imp => exact h
  | all x p =>
    apply neg_cons
    intro d
    have k := d.gen (l_omit (x := fresh n Γ x p) (by unfold fresh; omega))
    have he : fw p ≤ fresh n Γ x p := by unfold fresh; omega
    have hn : fresh n Γ x p ≠ x := by unfold fresh; omega
    exact h (.mp (.hyp hm) (.mp (.closed (undo he hn)) k))

noncomputable def extend (n : Nat) (Γ : List Formula) (p : Formula) :=
  if D Γ p then Γ else witness n (neg p :: Γ) p

noncomputable def chain (Γ : List Formula) : Nat → List Formula
  | 0 => Γ
  | n+1 => extend n (chain Γ n) (question n)

theorem chain_cons (h : Cons Γ) (n : Nat) : Cons (chain Γ n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [chain,extend]; split
    · exact ih
    exact witness_cons n (neg_cons (by assumption)) (List.Mem.head _)

theorem chain_step (n : Nat) (h : p ∈ chain Γ n) : p ∈ chain Γ (n+1) := by
  rw [chain,extend]; split
  · exact h
  exact witness_mem n _ _ (List.Mem.tail _ h)

theorem chain_mono {n m : Nat} (k : n ≤ m) (h : p ∈ chain Γ n) : p ∈ chain Γ m := by
  induction k with
  | refl => exact h
  | step _ ih => exact chain_step _ ih

def T (Γ : List Formula) (p : Formula) := ∃ n, D (chain Γ n) p

theorem T.proved (d : Proof p) : T Γ p := ⟨0,.closed d⟩

theorem T.given (h : p ∈ Γ) : T Γ p := ⟨0,.hyp h⟩

theorem T.mp (f : T Γ (.imp p q)) (d : T Γ p) : T Γ q := by
  obtain ⟨i,hi⟩ := f; obtain ⟨j,hj⟩ := d
  exact ⟨max i j, .mp (hi.weaken (fun _ h => chain_mono (Nat.le_max_left _ _) h))
    (hj.weaken (fun _ h => chain_mono (Nat.le_max_right _ _) h))⟩

theorem T.decides (Γ : List Formula) (p : Formula) : T Γ p ∨ T Γ (neg p) := by
  obtain ⟨n,_,e⟩ := unbounded p 0
  by_cases h : D (chain Γ n) p
  · exact .inl ⟨n,h⟩
  right; refine ⟨n+1,.hyp ?_⟩
  rw [chain,e,extend,ite_eq_right h]
  exact witness_mem n _ _ (List.Mem.head _)

theorem T.false_of_bot (h : Cons Γ) (d : T Γ .bot) : False := by
  obtain ⟨n,hn⟩ := d; exact chain_cons h n hn

theorem T.neg_iff (h : Cons Γ) : T Γ (neg p) ↔ ¬ T Γ p :=
  ⟨fun f k => (f.mp k).false_of_bot h,fun k => (decides Γ p).resolve_left k⟩

theorem T.imp_iff : T Γ (.imp p q) ↔ (T Γ p → T Γ q) := by
  refine ⟨mp,fun f => ?_⟩
  rcases decides Γ p with h|h
  · obtain ⟨n,hn⟩ := f h
    exact ⟨n,hn.lift⟩
  obtain ⟨n,hn⟩ := h
  exact ⟨n,.discharge (.elim (.mp hn.wk .top))⟩

theorem T.counter (h : ¬ T Γ (.all x p)) (B : Nat) :
    ∃ y ≥ B, T Γ (neg (p.inst x (.var y))) := by
  obtain ⟨n,hn,e⟩ := unbounded (.all x p) B
  have nh : ¬ D (chain Γ n) (.all x p) := fun k => h ⟨n,k⟩
  refine ⟨fresh n (neg (.all x p) :: chain Γ n) x p,by unfold fresh; omega,n+1,.hyp ?_⟩
  rw [chain,e,extend,ite_eq_right nh]
  exact List.Mem.head _

#print axioms chain_cons
#print axioms T.counter
end ConjectureMachines.Zf173.Logic.PAInterp.Hilb
