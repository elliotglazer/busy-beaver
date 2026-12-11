import FreshNF145
namespace Quine.Fresh
open NFUCut
variable {V : Type} [Nonempty V] {γ σ : Types} {n : Nat} {v : Env V → Env V}
variable (M : NFUCut.Model V)

abbrev Enc (γ : Types) (p : Env V → Prop) :=
  ∀ {n σ v}, Context (V:=V) n σ γ v →
    Pack n σ (fun φ : Fml => fun δ => φ.strat δ = true)
      (fun φ e => Sat M.mem M.isSet φ e ↔ p (v e))

-- Constructors can allocate disjoint parameter/binder names. The right
-- operand is compiled only after allocating names for the left.
omit [Nonempty V] in
theorem binary {p r : Env V → Prop} (l : Enc M γ p) (h : Enc M γ r)
    (f : Fml → Fml → Fml) (b : Prop → Prop → Prop)
    (ty : ∀ a c δ, a.strat δ = true → c.strat δ = true → (f a c).strat δ = true)
    (sat : ∀ a c e, Sat M.mem M.isSet (f a c) e ↔
      b (Sat M.mem M.isSet a e) (Sat M.mem M.isSet c e)) :
    Enc M γ (fun e => b (p e) (r e)) := by
  intro n σ v g
  refine ((l g).join fun _ _ t j => h (g.weaken t j)).map (fun z => f z.1 z.2)
    (fun z δ k => ty _ _ δ k.1 k.2) ?_
  intro z e k
  exact (sat _ _ e).trans (by rw [k.1,k.2])

def quant (b : Bool) (p : V → Prop) := if b then ∃ x, p x else ∀ x, p x
def binder (b : Bool) (k : Nat) (φ : Fml) := if b then φ.ex k else φ.all k

theorem quantifier {i : Nat} {p : Env V → Prop} (b : Bool)
    (ih : Enc M (push i γ) p) : Enc M γ (fun e => quant b fun x => p (push x e)) := by
  intro n σ v g
  obtain ⟨m,τ,a,φ,l,j,t,s⟩ := ih (g.enter i)
  refine ⟨m,τ,a,binder b n φ,by omega,?_,?_,?_⟩
  · exact fun k h => (j k (by omega)).trans (Function.update_of_ne (Nat.ne_of_lt h) _ _)
  · intro δ d
    cases b <;> exact t δ d
  · intro e r
    have sat (x : V) : Sat M.mem M.isSet φ (Function.update e n x) ↔
        p (push x (v e)) := by
      have u := s (Function.update e n x)
        (fun k m h => (Function.update_of_ne (by omega : k ≠ n) _ _).trans (r k (by omega) h))
      simpa only [g.same, Function.update_self] using u
    cases b with
    | false => exact forall_congr' sat
    | true => exact M.sat_ex.trans (exists_congr sat)

theorem encode {p : Env V → Prop} (d : D M.mem γ p) : Enc M γ p := by
  induction d with
  | eq x y =>
    intro n σ v h
    refine (h.two x y).map (fun z => .eq z.1 z.2) ?_ ?_
    · exact fun z δ k => by simp only [Fml.strat,k.1,k.2,beq_self_eq_true]
    · exact fun z e k => by simp only [Sat,k.1,k.2]
  | mem x y =>
    intro n σ v h
    refine (h.two x y).map (fun z => .mem z.1 z.2) ?_ ?_
    · exact fun z δ k => by simp only [Fml.strat,k.1,k.2,beq_self_eq_true]
    · exact fun z e k => by simp only [Sat,k.1,k.2]
  | neg _ ih =>
    intro n σ v h
    exact (ih h).map Fml.neg (fun _ _ t => t) (fun _ _ t => not_congr t)
  | and _ _ a b =>
    exact binary M a b .and And (fun _ _ _ h k => by simp [Fml.strat,h,k]) (fun _ _ _ => Iff.rfl)
  | or _ _ a b =>
    exact binary M a b .or Or (fun _ _ _ h k => by simp [Fml.or,Fml.strat,h,k]) (fun _ _ _ => M.sat_or)
  | imp _ _ a b =>
    exact binary M a b .imp (fun p q => p → q)
     (fun _ _ _ h k => by simp [Fml.imp,Fml.strat,h,k]) (fun _ _ _ => M.sat_imp)
  | iff _ _ a b =>
    exact binary M a b .iff Iff (fun _ _ _ h k => by simp [Fml.iff,Fml.imp,Fml.strat,h,k])
      (fun _ _ _ => M.sat_iff)
  | all _ _ ih => exact quantifier M false ih
  | ex _ _ ih => exact quantifier M true ih

-- Only variable 0 is live. Every other free argument becomes a parameter.
theorem comprehension {p : Env V → Prop} (d : D M.mem γ p) (ρ : Env V) :
    ∃ S, ∀ x, M.mem x S ↔ p (push x ρ) := by
  let v (e : Env V) := push (e 0) ρ
  have h : Context 1 γ γ v := by
    intro j
    cases j with
    | zero => exact .inl ⟨0,by decide,rfl,fun _ => rfl⟩
    | succ j => exact .inr ⟨ρ j,fun _ => rfl⟩
  obtain ⟨m,τ,a,φ,_,_,t,s⟩ := encode M d h
  obtain ⟨S,_,w⟩ := M.comp τ φ 0 (t τ (fun _ _ => rfl)) a
  refine ⟨S,fun x => (w x).trans ?_⟩
  have u := s (Function.update a 0 x)
    (fun k l _ => Function.update_of_ne (by omega : k ≠ 0) _ _)
  simpa only [v, Function.update_self] using u

def pure (allSet : ∀ x, M.isSet x) : NF V where
  mem := M.mem
  ext := M.ext (allSet _) (allSet _)
  comp := comprehension M

#print axioms Quine.Fresh.comprehension
end Quine.Fresh
