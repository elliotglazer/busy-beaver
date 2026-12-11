import CoreArith
import Universe

namespace Quine
open NFUCut
variable {V : Type} {γ σ : Types} {i : Nat}

abbrev Supply (V : Type) (γ σ : Types) := ∀ j, T V γ (σ j)
def atEnv (v : Supply V γ σ) (e : Env V) : Env V := fun j => v j e
def bind (v : Supply V γ σ) (k : Nat) : Supply V (push (σ k) γ) σ :=
  fun j => if h : j=k then h.symm ▸ (top : T V (push (σ k) γ) (σ k)) else (v j).up

theorem atBind (v : Supply V γ σ) (k : Nat) (e : Env V) (x : V) :
    atEnv (bind v k) (push x e) = Function.update (atEnv v e) k x := by
  funext j
  by_cases h : j=k
  · subst j
    simp [atEnv,bind,top,ix,push]
  · simp [atEnv,bind,h]
    rfl

theorem sameD {M : V → V → Prop} {a b : Nat} (x : T V γ a) (y : T V γ b) (h : a=b) :
    D M γ (fun e => x e = y e) := by subst b; exact D.eq x y
theorem edgeD {M : V → V → Prop} {a b : Nat} (x : T V γ a) (y : T V γ b) (h : b=a+1) :
    D M γ (fun e => M (x e) (y e)) := by subst b; exact D.mem x y

-- Interpret the named-variable syntax used by the Specker proof. Its isSet
-- atom always evaluates to True, witnessed by x=x.
theorem named (M : V → V → Prop) (σ : Types) (φ : Fml) (h : φ.strat σ = true)
    {γ : Types} (v : Supply V γ σ) :
    D M γ (fun e => Sat M (fun _ => True) φ (atEnv v e)) := by
  induction φ generalizing γ with
  | mem x y =>
    have h' : σ y = σ x+1 := by simpa [Fml.strat] using h
    exact edgeD (M:=M) (v x) (v y) h'
  | eq x y =>
    have h' : σ x = σ y := by simpa [Fml.strat] using h
    exact sameD (M:=M) (v x) (v y) h'
  | set x => exact (D.eq (M:=M) (v x) (v x)).congr fun _ => iff_of_true rfl trivial
  | neg φ ih => exact (ih h v).neg
  | and φ ψ ih ig =>
    have t : φ.strat σ = true ∧ ψ.strat σ = true := by simpa [Fml.strat] using h
    exact (ih t.1 v).and (ig t.2 v)
  | all k φ ih =>
    refine (D.all (σ k) (ih h (bind v k))).congr fun e => ?_
    simp only [Sat,atBind]

def NF.cut (N : NF V) : NFUCut.Model V where
  mem := N.mem
  isSet := fun _ => True
  isSet_of_mem := fun _ => trivial
  ext := fun _ _ => N.ext
  comp := by
    intro σ φ k h ρ
    let v : Supply V (fun _ => 0) σ := fun j => par (ρ j)
    obtain ⟨s,p⟩ := N.comp (named N.mem σ φ h (bind v k)) ρ
    refine ⟨s,trivial,fun x => ?_⟩
    have u := p x
    rw [atBind] at u
    exact u

theorem relevel (d : Nat) (σ : Types) (φ : Fml) (h : φ.strat σ = true) :
    φ.strat (fun j => d+σ j) = true := by
  induction φ with
  | mem x y =>
    have t : σ y = σ x+1 := by simpa [Fml.strat] using h
    simp [Fml.strat,t,Nat.add_assoc]
  | eq x y =>
    have t : σ x = σ y := by simpa [Fml.strat] using h
    simp [Fml.strat,t]
  | set => rfl
  | neg _ ih => exact ih h
  | and φ ψ ih ig =>
    have t : φ.strat σ = true ∧ ψ.strat σ = true := by simpa [Fml.strat] using h
    exact Bool.and_eq_true_iff.mpr ⟨ih t.1,ig t.2⟩
  | all _ _ ih => exact ih h

namespace NF
open NFUCut.Model
variable (N : NF V) [Nonempty V]
theorem succD (x y : T V γ (i+6)) : D N.mem γ (fun e => N.cut.succ (x e) = y e) := by
  let σ : Types := fun j => i+4+σN j
  let v : Supply V γ σ
    | 0 => x
    | 1 => y
    | _ => par N.cut.zero
  have h : (fSuccEq 1 0).strat σ = true := relevel (i+4) σN _ rfl
  exact (named N.mem σ (fSuccEq 1 0) h v).congr fun e =>
    (N.cut.sat_fSuccEq (s:=1) (k:=0) (atEnv v e) (by decide) (by decide)).trans eq_comm
#print axioms Quine.NF.succD
end NF
end Quine
