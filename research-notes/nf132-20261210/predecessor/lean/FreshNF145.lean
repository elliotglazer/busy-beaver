import CoreCut
import Strat
namespace Quine.Fresh
variable {V A B C : Type} {γ σ τ : Types} {n m i : Nat}

/-- Existing variable names below n keep their types. -/
def Agree (n : Nat) (σ τ : Types) := ∀ k, k<n → τ k = σ k
def Fixed (n m : Nat) (a e : Env V) := ∀ k, n ≤ k → k < m → e k = a k
/-- Allocate a finite fresh segment [n,m), some of whose values are fixed
parameters. All syntax and all matching data are chosen before evaluation. -/
def Pack (n : Nat) (σ : Types) (check : A → Types → Prop) (ok : A → Env V → Prop) :=
  ∃ (m : Nat) (τ : Types) (a : Env V) (t : A), n ≤ m ∧ Agree n σ τ ∧
    (∀ δ, Agree m τ δ → check t δ) ∧ (∀ e, Fixed n m a e → ok t e)

theorem Pack.map {c : A → Types → Prop} {p : A → Env V → Prop}
    {d : B → Types → Prop} {r : B → Env V → Prop}
    (h : Pack n σ c p) (f : A → B) (t : ∀ a δ, c a δ → d (f a) δ)
    (u : ∀ a e, p a e → r (f a) e) : Pack n σ d r := by
  obtain ⟨m,τ,v,a,l,k,i,j⟩ := h
  exact ⟨m,τ,v,f a,l,k,fun δ g => t a δ (i δ g),fun e g => u a e (j e g)⟩

theorem Pack.join {c : A → Types → Prop} {p : A → Env V → Prop}
    {d : B → Types → Prop} {r : B → Env V → Prop}
    (h : Pack n σ c p) (k : ∀ m τ, n ≤ m → Agree n σ τ → Pack m τ d r) :
    Pack n σ (fun z : A × B => fun δ => c z.1 δ ∧ d z.2 δ)
      (fun z e => p z.1 e ∧ r z.2 e) := by
  obtain ⟨m,τ,v,a,l,t,i,j⟩ := h
  obtain ⟨b,υ,w,y,o,u,f,g⟩ := k m τ l t
  refine ⟨b,υ,(fun x => if x<m then v x else w x),(a,y),Nat.le_trans l o,?_,?_,?_⟩
  · exact fun x h => (u x (Nat.lt_of_lt_of_le h l)).trans (t x h)
  · intro δ s
    exact ⟨i δ (fun x h => (s x (Nat.lt_of_lt_of_le h o)).trans (u x h)),f δ s⟩
  · intro e s
    exact ⟨j e fun x h z => (s x h (Nat.lt_of_lt_of_le z o)).trans (ite_eq_left z),
      g e fun x h z => (s x (Nat.le_trans l h) z).trans (ite_eq_right (Nat.not_lt_of_le h))⟩

-- A context is a substitution sending each free variable either to an
-- existing typed name or to an arbitrary fixed parameter.
def Atom (n : Nat) (σ : Types) (i : Nat) (f : Env V → V) :=
  (∃ k, k<n ∧ σ k=i ∧ ∀ e, f e=e k) ∨ ∃ a, ∀ e, f e=a
def Context (n : Nat) (σ γ : Types) (v : Env V → Env V) :=
  ∀ j, Atom n σ (γ j) (fun e => v e j)
variable {v : Env V → Env V}

theorem Context.weaken (h : Context n σ γ v) (l : n ≤ m) (t : Agree n σ τ) :
    Context m τ γ v := by
  intro j
  rcases h j with ⟨k,b,i,g⟩|r
  · exact .inl ⟨k,Nat.lt_of_lt_of_le b l,(t _ b).trans i,g⟩
  · exact .inr r
theorem Context.same (h : Context n σ γ v) (e : Env V) (x : V) :
    v (Function.update e n x) = v e := by
  funext j
  rcases h j with ⟨k,b,_,g⟩|⟨a,g⟩
  · exact (g _).trans ((Function.update_of_ne (Nat.ne_of_lt b) x e).trans (g e).symm)
  · exact (g _).trans (g e).symm

theorem Context.enter (h : Context n σ γ v) (i : Nat) :
    Context (n+1) (Function.update σ n i) (push i γ) (fun e => push (e n) (v e)) := by
  intro j
  cases j with
  | zero => exact .inl ⟨n,Nat.lt_succ_self _,Function.update_self _ _ _,fun _ => rfl⟩
  | succ j =>
    exact h.weaken (Nat.le_succ n) (fun k p => Function.update_of_ne (Nat.ne_of_lt p) i σ) j

theorem Context.atom (h : Context n σ γ v) (x : T V γ i) :
    Atom n σ i (fun e => x (v e)) := by
  rcases x.atom with ⟨j,g,b⟩|⟨a,b⟩
  · rw [b,←g]
    exact h j
  · exact .inr ⟨a,by rw [b]; intro; rfl⟩

theorem Atom.allocate [Nonempty V] {f : Env V → V} (h : Atom n σ i f) :
    Pack n σ (fun k δ => δ k=i) (fun k e => e k=f e) := by
  rcases h with ⟨k,l,t,p⟩|⟨a,p⟩
  · exact ⟨n,σ,fun _ => Classical.arbitrary V,k,Nat.le_refl _,fun _ _ => rfl,
      fun _ g => (g _ l).trans t,fun e _ => (p e).symm⟩
  · refine ⟨n+1,Function.update σ n i,fun _ => a,n,Nat.le_succ _,?_,?_,?_⟩
    · exact fun k l => Function.update_of_ne (Nat.ne_of_lt l) i σ
    · exact fun _ g => (g _ (Nat.lt_succ_self _)).trans (Function.update_self _ _ _)
    · exact fun e g => (g n (Nat.le_refl _) (Nat.lt_succ_self _)).trans (p e).symm

theorem Context.two [Nonempty V] {j : Nat} (h : Context n σ γ v)
    (x : T V γ i) (y : T V γ j) :
    Pack n σ (fun z : Nat × Nat => fun δ => δ z.1=i ∧ δ z.2=j)
      (fun z e => e z.1=x (v e) ∧ e z.2=y (v e)) :=
  (h.atom x).allocate.join (fun _ _ l t => ((h.weaken l t).atom y).allocate)

end Quine.Fresh
