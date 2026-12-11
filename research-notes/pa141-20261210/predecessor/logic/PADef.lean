module

public import PASetModel

/-!
# Uniform definability with parameters

An environment of size n varies the first n names. Above that cutoff the given
enumeration is fixed and names every element. Thus a constant can always be
represented beyond the current cutoff. Quantification opens just the next name.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp

structure Env (M : Space) (n : Nat) where
  get : Fin n → M.U

variable {M : Space} {n : Nat}

def Env.trim (e : Env M (n+1)) : Env M n := ⟨fun i => e.get ⟨i.val,by omega⟩⟩
def Env.last (e : Env M (n+1)) := e.get ⟨n,Nat.lt_succ_self _⟩
def Env.take (M : Space) (n : Nat) (ρ : Nat → M.U) : Env M n := ⟨fun i => ρ i.val⟩

theorem Env.trim_take (ρ : Nat → M.U) (a : M.U) :
    (Env.take M (n+1) (upd ρ n a)).trim = Env.take M n ρ := by
  unfold trim take; congr 1; funext i; exact upd_ne (Nat.ne_of_lt i.isLt)

theorem Env.last_take (ρ : Nat → M.U) (a : M.U) :
    (Env.take M (n+1) (upd ρ n a)).last = a := upd_self _ _ _

inductive Term : (Env M n → M.U) → Prop where
  | var (i : Fin n) : Term (fun e => e.get i)
  | const (a : M.U) : Term (fun _ => a)

theorem Term.top : Term (fun e : Env M (n+1) => e.last) := .var _

theorem Term.up {x : Env M n → M.U} (h : Term x) :
    Term (fun e : Env M (n+1) => x e.trim) := by
  cases h with
  | var i => exact .var ⟨i.val,by omega⟩
  | const a => exact .const _

theorem Term.realize {x : Env M n → M.U} (h : Term x) :
    ∃ i, ∀ ρ : Nat → M.U, (∀ j ≥ n, ρ j = M.draw j) → ρ i = x (Env.take M n ρ) := by
  cases h with
  | var i => exact ⟨i.val,fun _ _ => rfl⟩
  | const a =>
    obtain ⟨i,hi,he⟩ := M.rich a n
    exact ⟨i,fun ρ hρ => (hρ _ hi).trans he⟩

/-- A formula representing the whole family in all assignments with the prescribed tail. -/
def DF (p : Env M n → Prop) :=
  ∃ φ : FOFormula, ∀ ρ : Nat → M.U, (∀ j ≥ n, ρ j = M.draw j) →
    (M.sat ρ φ ↔ p (Env.take M n ρ))

namespace DF
variable {P Q : Env M n → Prop} {a b : Env M n → M.U}

theorem eq (ha : Term a) (hb : Term b) : DF (fun e => a e = b e) := by
  obtain ⟨x,hx⟩ := ha.realize; obtain ⟨y,hy⟩ := hb.realize
  exact ⟨.eq x y, fun ρ h => by rw [Frame.sat,hx ρ h,hy ρ h]⟩

theorem mem (ha : Term a) (hb : Term b) : DF (fun e => M.mem (a e) (b e)) := by
  obtain ⟨x,hx⟩ := ha.realize; obtain ⟨y,hy⟩ := hb.realize
  exact ⟨.mem x y, fun ρ h => by rw [Frame.sat,hx ρ h,hy ρ h]⟩

theorem const (A : Prop) : DF (M := M) (n := n) (fun _ => A) := by
  by_cases h : A
  · exact ⟨.top,fun _ _ => ⟨fun _ => h,fun _ => fun e => e⟩⟩
  exact ⟨.bot,fun _ _ => ⟨fun e => False.elim e, fun e => h e⟩⟩

theorem imp (p : DF P) (q : DF Q) : DF (fun e => P e → Q e) := by
  obtain ⟨A,hA⟩ := p; obtain ⟨B,hB⟩ := q
  exact ⟨.imp A B, fun ρ h => imp_congr (hA ρ h) (hB ρ h)⟩

theorem neg (p : DF P) : DF (fun e => ¬P e) := p.imp (const False)

theorem and (p : DF P) (q : DF Q) : DF (fun e => P e ∧ Q e) := by
  obtain ⟨A,hA⟩ := p; obtain ⟨B,hB⟩ := q
  exact ⟨.and A B, fun ρ h => (M.sat_and ρ A B).trans (and_congr (hA ρ h) (hB ρ h))⟩

theorem or (p : DF P) (q : DF Q) : DF (fun e => P e ∨ Q e) := by
  obtain ⟨A,hA⟩ := p; obtain ⟨B,hB⟩ := q
  exact ⟨.or A B, fun ρ h => (M.sat_or ρ A B).trans (or_congr (hA ρ h) (hB ρ h))⟩

theorem iff (p : DF P) (q : DF Q) : DF (fun e => P e ↔ Q e) := by
  obtain ⟨A,hA⟩ := p; obtain ⟨B,hB⟩ := q
  exact ⟨.iff A B, fun ρ h => (M.sat_iff ρ A B).trans (iff_congr (hA ρ h) (hB ρ h))⟩

theorem congr (p : DF P) (h : ∀ e, P e ↔ Q e) : DF Q := by
  obtain ⟨A,hA⟩ := p; exact ⟨A,fun ρ hρ => (hA ρ hρ).trans (h _)⟩

theorem all {R : Env M n → M.U → Prop}
    (p : DF (fun e : Env M (n+1) => R e.trim e.last)) : DF (fun e => ∀ d, R e d) := by
  obtain ⟨A,hA⟩ := p
  refine ⟨.all n A,fun ρ hρ => ?_⟩
  rw [Frame.sat]
  refine forall_congr' (fun d => ?_)
  have h : ∀ j ≥ n+1, upd ρ n d j = M.draw j :=
    fun i hi => (upd_ne (by omega)).trans (hρ _ (by omega))
  have e := hA _ h
  simpa only [Env.trim_take, Env.last_take] using e

theorem ex {R : Env M n → M.U → Prop}
    (p : DF (fun e : Env M (n+1) => R e.trim e.last)) : DF (fun e => ∃ d, R e d) := by
  obtain ⟨A,hA⟩ := p
  refine ⟨.ex n A,fun ρ hρ => ?_⟩
  rw [Frame.sat_ex]
  refine exists_congr (fun d => ?_)
  have h : ∀ j ≥ n+1, upd ρ n d j = M.draw j :=
    fun i hi => (upd_ne (by omega)).trans (hρ _ (by omega))
  have e := hA _ h
  simpa only [Env.trim_take, Env.last_take] using e

end DF

def Def1 (M : Space) (P : M.U → Prop) :=
  ∀ {k : Nat} {x : Env M k → M.U}, Term x → DF (fun e => P (x e))

def Def2 (M : Space) (P : M.U → M.U → Prop) :=
  ∀ {k : Nat} {x y : Env M k → M.U}, Term x → Term y → DF (fun e => P (x e) (y e))

def Def3 (M : Space) (P : M.U → M.U → M.U → Prop) :=
  ∀ {k : Nat} {x y z : Env M k → M.U}, Term x → Term y → Term z →
    DF (fun e => P (x e) (y e) (z e))

theorem Space.sep (M : Space) (a : M.U) {P : M.U → Prop} (hp : Def1 M P) :
    ∃ z, ∀ u, M.mem u z ↔ M.mem u a ∧ P u := by
  obtain ⟨φ,hφ⟩ := hp (Term.top (M := M) (n := 0))
  obtain ⟨z,hz⟩ := M.separate a 0 φ M.draw
  refine ⟨z,fun u => (hz u).trans (and_congr_right (fun _ => ?_))⟩
  have h := hφ (upd M.draw 0 u) (fun i hi => upd_ne (by omega))
  simpa only [Env.last_take] using h

#print axioms Space.sep
end ConjectureMachines.Zf173.Logic.PAInterp
