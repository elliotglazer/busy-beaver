import Build145
namespace Forward
open Quine NF188.Relabel.Syntax VariableMarker
variable {V : Type} {γ : Types} {i j : Nat}
namespace Ops
variable (A : Ops V)
local infixl:70 " ⬝ " => A.app
open Classical
noncomputable def bit (p : Prop) := if p then A.yes else A.no

theorem yes_iff {p : Prop} : A.bit p = A.yes ↔ p := by
  by_cases h : p
  · simp [bit,h]
  · simp [bit,h,A.ne.symm]

theorem no_iff {p : Prop} : A.bit p = A.no ↔ ¬p := by
  by_cases h : p
  · simp [bit,h,A.ne]
  · simp [bit,h]

theorem test_bit (x y : V) : A.test ⬝ A.K x ⬝ y = A.bit (x = y) := by
  by_cases h : x=y
  · exact ((A.eqTrue x y).mpr h).trans (A.yes_iff.mpr h).symm
  · exact ((A.eqFalse x y).mpr h).trans (A.no_iff.mpr h).symm

theorem sep : ∃ z, A.yes ⬝ z ≠ A.no ⬝ z := by
  apply Classical.byContradiction
  intro h
  exact A.ne (A.ext fun z => Classical.byContradiction fun n => h ⟨z,n⟩)

def isSet (x : V) := ∀ u, x ⬝ u = A.yes ∨ x ⬝ u = A.no
def mem (x y : V) := A.isSet y ∧ y ⬝ x = A.yes

theorem set_ext {x y : V} (a : A.isSet x) (b : A.isSet y)
    (h : ∀ z, A.mem z x ↔ A.mem z y) : x=y := by
  apply A.ext
  intro z
  rcases a z with p|p
  · exact p.trans ((h z).mp ⟨a,p⟩).2.symm
  rcases b z with q|q
  · exact ((h z).mpr ⟨b,q⟩).2.trans q.symm
  exact p.trans q.symm
end Ops

variable {A : Ops V} {P R : Env V → Prop} {f g : Env V → V}
local infixl:70 " ⬝ " => A.app
def Truth (A : Ops V) (γ : Types) (P : Env V → Prop) :=
  ∀ i, Build A γ i (fun e => A.bit (P e))

namespace Build
theorem eq (x : Build A γ i f) (y : Build A γ i g) :
    Build A γ i (fun e => A.bit (f e = g e)) :=
  (((Build.par A.test).app x.lift).app y).congr fun _ => A.test_bit _ _

theorem raise (h : Build A γ i (fun e => A.bit (P e))) :
    Build A γ (i+1) (fun e => A.bit (P e)) := by
  apply (h.lift.eq (.par (A.K A.yes))).congr
  intro e
  apply congrArg A.bit
  exact propext ⟨fun e => A.yes_iff.mp (k_inj _ e), fun a => congrArg A.K (A.yes_iff.mpr a)⟩

theorem lower (h : Build A γ (i+1) (fun e => A.bit (P e))) :
    Build A γ i (fun e => A.bit (P e)) := by
  obtain ⟨z,d⟩ := A.sep
  apply ((h.app (.par z)).eq (.par (A.yes ⬝ z))).congr
  intro e
  apply congrArg A.bit
  apply propext
  by_cases p : P e
  · rw [A.yes_iff.mpr p]
    exact iff_of_true rfl p
  · rw [A.no_iff.mpr p]
    exact iff_of_false d.symm p

theorem truth (h : Build A γ i (fun e => A.bit (P e))) : Truth A γ P := by
  have up (n : Nat) : Build A γ (i+n) (fun e => A.bit (P e)) := by
    induction n with
    | zero => exact h
    | succ _ ih => exact ih.raise
  have down (n : Nat) : Build A γ n (fun e => A.bit (P e)) →
      Build A γ 0 (fun e => A.bit (P e)) := by
    induction n with
    | zero => exact id
    | succ _ ih => exact fun e => ih e.lower
  intro n
  induction n with
  | zero => exact down i (up 0)
  | succ _ ih => exact ih.raise

theorem pairTerm (x : Build A γ i f) (y : Build A γ i g) :
    Build A γ (i+3) (fun e => pair A.toBasis A.B (f e) (g e)) :=
  ((Build.par (pairing A.toBasis A.B)).app (x.up 4)).app (y.up 3)
end Build
namespace Truth

theorem congr (p : Truth A γ P) (e : ∀ v, P v ↔ R v) : Truth A γ R :=
  fun i => (p i).congr fun v => congrArg A.bit (propext (e v))

theorem eq (x : Build A γ i f) (y : Build A γ i g) : Truth A γ (fun e => f e = g e) :=
  (x.eq y).truth

theorem neg (p : Truth A γ P) : Truth A γ (fun e => ¬P e) :=
  (eq (p 0) (.par A.no)).congr fun _ => A.no_iff

theorem and (p : Truth A γ P) (r : Truth A γ R) : Truth A γ (fun e => P e ∧ R e) := by
  apply (eq ((p 0).pairTerm (r 0)) (.par (pair A.toBasis A.B A.yes A.yes))).congr
  intro e
  constructor
  · intro h
    obtain ⟨a,b⟩ := pair_inj _ _ h
    exact ⟨A.yes_iff.mp a,A.yes_iff.mp b⟩
  · rintro ⟨a,b⟩
    rw [A.yes_iff.mpr a,A.yes_iff.mpr b]

theorem or (p : Truth A γ P) (r : Truth A γ R) : Truth A γ (fun e => P e ∨ R e) := by
  apply (p.neg.and r.neg).neg.congr
  intro e
  grind

theorem all (k : Nat) (p : Truth A (push k γ) P) :
    Truth A γ (fun e => ∀ x, P (push x e)) := by
  obtain ⟨g,h,t⟩ := (p (k+1)).lam
  apply (eq h (.par (A.K A.yes))).congr
  intro e
  constructor
  · intro a x
    have b := t e x
    rw [a,A.k_app] at b
    exact A.yes_iff.mp b.symm
  · intro a
    apply A.ext
    intro x
    rw [t,A.k_app,A.yes_iff.mpr (a x)]

theorem isSet (x : Build A γ (i+2) f) : Truth A γ (fun e => A.isSet (f e)) := by
  have a : Build A (push i γ) (i+1) (fun e => e 0) := .vr 0 0
  have b := (x.weaken i).app a
  exact all i ((eq b (.par A.yes)).or (eq b (.par A.no)))

theorem mem (x : Build A γ (i+1) f) (y : Build A γ (i+2) g) :
    Truth A γ (fun e => A.mem (f e) (g e)) :=
  (isSet y).and (eq (y.app x) (.par A.yes))

theorem collect (p : Truth A (push i γ) P) (e : Env V) :
    ∃ s, A.isSet s ∧ ∀ a, A.mem a s ↔ P (push a e) := by
  obtain ⟨g,_,t⟩ := (p (i+1)).lam
  have z : A.isSet (g e) := by
    intro a
    rw [t]
    by_cases h : P (push a e)
    · exact .inl (A.yes_iff.mpr h)
    · exact .inr (A.no_iff.mpr h)
  refine ⟨g e,z,fun a => ?_⟩
  change (A.isSet (g e) ∧ g e ⬝ a = A.yes) ↔ P (push a e)
  rw [t,A.yes_iff]
  exact and_iff_right z

end Truth
#print axioms Truth.all
#print axioms Truth.collect
end Forward
