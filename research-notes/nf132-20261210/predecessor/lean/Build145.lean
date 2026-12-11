import Named
import Syntax
namespace Forward
open Quine NF188.Relabel NF188.Relabel.Syntax

/-- Values at adjacent levels are related by application. A variable of
declared level i starts at i+1, leaving one level below for sethood. -/
structure Ops (V : Type) extends Basis V where
  test : V
  yes : V
  no : V
  ne : yes ≠ no
  eqTrue : ∀ x y, app (app test (K x)) y = yes ↔ x = y
  eqFalse : ∀ x y, app (app test (K x)) y = no ↔ x ≠ y

variable {V : Type} {γ : Types} {i j : Nat}
inductive Build (A : Ops V) (γ : Types) : Nat → (Env V → V) → Prop where
  | vr (k m : Nat) : Build A γ (γ k + 1 + m) (fun e => kpow A.toBasis m (e k))
  | par (a : V) {l : Nat} : Build A γ l (fun _ => a)
  | app {l : Nat} {f g} : Build A γ (l+1) f → Build A γ l g →
      Build A γ l (fun e => A.app (f e) (g e))

namespace Build
variable {A : Ops V} {f g : Env V → V}
local infixl:70 " ⬝ " => A.app

theorem congr (d : Build A γ j f) (e : ∀ v, f v = g v) : Build A γ j g :=
  funext e ▸ d

theorem atom (x : T V γ j) : Build A γ (j+1) x.val := by
  rcases x.atom with ⟨k,rfl,h⟩ | ⟨a,h⟩
  · rw [h]
    exact .vr k 0
  · rw [h]
    exact .par a

theorem lift (d : Build A γ j f) : Build A γ (j+1) (fun e => A.K (f e)) := by
  induction d with
  | vr k m => exact .vr k (m+1)
  | par a => exact .par _
  | app a b ha hb =>
    apply congr (((Build.par A.B).app ha).app hb)
    intro e
    apply A.ext
    intro x
    simp only [A.b_app,A.k_app]

theorem up (d : Build A γ j f) (m : Nat) :
    Build A γ (j+m) (fun e => kpow A.toBasis m (f e)) := by
  induction m with
  | zero => exact d
  | succ m ih => exact ih.lift

theorem weaken (d : Build A γ j f) (k : Nat) :
    Build A (push k γ) j (fun e => f (fun z => e (z+1))) := by
  induction d with
  | vr z m => exact .vr (z+1) m
  | par a => exact .par a
  | app _ _ ha hb => exact .app ha hb

/-- Semantic stratified bracket abstraction. The resulting denotation
is itself built from variables, parameters, lifted leaves and application. -/
theorem abstractAt (d : Build A (push i γ) j f) (l : i+1 ≤ j) :
    ∃ g, Build A γ (j+1) g ∧ ∀ e x, g e ⬝ kpow A.toBasis (j-(i+1)) x = f (push x e) := by
  induction d with
  | vr k m =>
    cases k with
    | zero =>
      refine ⟨_,.par (val A.toBasis A.B (fun _ => A.B) idT),?_⟩
      intro e x
      rw [VariableMarker.ident]
      change kpow A.toBasis (i+1+m-(i+1)) x = kpow A.toBasis m x
      rw [Nat.add_sub_cancel_left]
    | succ k =>
      exact ⟨_,.vr k (m+1),fun e x => A.k_app _ _⟩
  | par a => exact ⟨_,.par (A.K a),fun _ _ => A.k_app _ _⟩
  | @app j u v _ _ hu hv =>
    obtain ⟨s,hs,es⟩ := hu (by omega)
    obtain ⟨t,ht,et⟩ := hv l
    refine ⟨_,((Build.par A.B).app hs).app ht,?_⟩
    intro e x
    rw [A.b_app,et]
    have e' := es e x
    rw [show j+1-(i+1) = j-(i+1)+1 by omega] at e'
    exact congrArg (fun a => a ⬝ v (push x e)) e'

theorem lam (d : Build A (push i γ) (i+1) f) :
    ∃ g, Build A γ (i+2) g ∧ ∀ e x, g e ⬝ x = f (push x e) := by
  obtain ⟨g,h,p⟩ := d.abstractAt (Nat.le_refl _)
  rw [Nat.sub_self] at p
  exact ⟨g,h,p⟩
end Build
#print axioms Build.lam
end Forward
