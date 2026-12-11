import Truth145
namespace Forward
open Quine NFUCut
variable {V : Type} {γ : Types}
namespace Ops
variable (A : Ops V)

def bump (σ : Types) : Types := fun j => σ j + 1

theorem named (σ : Types) (φ : Fml) (h : φ.strat σ = true)
    (v : Supply V γ (bump σ)) :
    Truth A γ (fun e => Sat A.mem A.isSet φ (atEnv v e)) := by
  induction φ generalizing γ with
  | mem x y =>
    have t : σ y = σ x+1 := by simpa [Fml.strat] using h
    have a := Build.atom (A:=A) (v x)
    have b := Build.atom (A:=A) (v y)
    have e : bump σ y + 1 = bump σ x + 2 := by simp [bump,t]
    exact Truth.mem (i:=bump σ x) a (Eq.mp (congrArg (fun l => Build A γ l (v y).val) e) b)
  | eq x y =>
    have t : σ y = σ x := (show σ x = σ y by simpa [Fml.strat] using h).symm
    have a := Build.atom (A:=A) (v x)
    have b := Build.atom (A:=A) (v y)
    have e : bump σ y + 1 = bump σ x + 1 := by simp [bump,t]
    exact Truth.eq a (Eq.mp (congrArg (fun l => Build A γ l (v y).val) e) b)
  | set x => exact Truth.isSet (i:=σ x) (Build.atom (v x))
  | neg _ ih => exact (ih h v).neg
  | and _ _ ih jh =>
    have b := Bool.and_eq_true_iff.mp h
    exact (ih b.1 v).and (jh b.2 v)
  | all k _ ih =>
    refine (Truth.all (bump σ k) (ih h (bind v k))).congr fun e => ?_
    simp only [Sat,atBind]

def nfu : Model V where
  mem := A.mem
  isSet := A.isSet
  isSet_of_mem := fun h => h.1
  ext := A.set_ext
  comp := by
    intro σ φ k h ρ
    let v : Supply V (fun _ => 0) (bump σ) := fun j => par (ρ j)
    obtain ⟨s,t,p⟩ := (A.named σ φ h (bind v k)).collect ρ
    refine ⟨s,t,fun x => ?_⟩
    have u := p x
    rw [atBind] at u
    exact u
end Ops

#print axioms Ops.named
#print axioms Ops.nfu
end Forward
