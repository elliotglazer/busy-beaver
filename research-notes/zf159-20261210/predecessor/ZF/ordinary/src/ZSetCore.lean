import Review
/- Private ZF project, 2026-12-05 UTC. Models, arbitrary slots and definability. -/
open OrdinaryReview ConjectureMachines.Zf173.Logic ConjectureMachines.Semantics.Zf173
namespace Hier
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {M : Str}

/-- Simultaneous renaming, with fresh binders starting at b. -/
def rename (f : Nat → Nat) (b : Nat) : FOFormula → FOFormula
  | .bot => .bot
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .imp p q => .imp (rename f b p) (rename f b q)
  | .all i p => .all b (rename (upd f i b) (b+1) p)

theorem renameSat (p : FOFormula) (f : Nat → Nat) (b : Nat)
    (g h : Nat → M.D)
    (ok : ∀ i, i < p.freshVar → f i < b ∧ g (f i) = h i) :
    sat M g (rename f b p) ↔ sat M h p := by
  induction p generalizing g h f b with
  | bot => rfl
  | eq i j | mem i j =>
    simp only [FOFormula.freshVar] at ok
    simp only [rename,sat,(ok i (by omega)).2,(ok j (by omega)).2]
  | imp p q ip iq =>
    simp only [FOFormula.freshVar] at ok
    rw [rename,sat,sat,ip f b g h (fun i hi => ok i (by omega)),
      iq f b g h (fun i hi => ok i (by omega))]
  | all i p ih =>
    simp only [FOFormula.freshVar] at ok
    rw [rename,sat,sat]
    apply forall_congr'
    intro a
    apply ih
    intro j hj
    by_cases e : j=i
    · simp [upd,e]
    · have z := ok j (by omega)
      simp [upd,e,Nat.ne_of_lt z.1,z.2,Nat.le_of_lt z.1]

def Un (M : Str) (P : M.D → Prop) :=
  ∃ p g, ∀ x, sat M (upd g 0 x) p ↔ P x

def Bin (M : Str) (R : M.D → M.D → Prop) :=
  ∃ p g, ∀ x y, sat M (upd (upd g 0 x) 1 y) p ↔ R x y

def Image (M : Str) :=
  ∀ a R, Bin M R → (∀ x, M.E x a → ∀ y z, R x y → R x z → y=z) →
    ∃ b, ∀ y, M.E y b ↔ ∃ x, M.E x a ∧ R x y

def Separate (M : Str) :=
  ∀ a P, Un M P → ∃ b, ∀ x, M.E x b ↔ M.E x a ∧ P x

theorem unAny (g : Nat → M.D) (p : FOFormula) (i : Nat) :
    Un M (fun x => sat M (upd g i x) p) := by
  let f := fun j => if j=i then 0 else j+1
  let h := fun j => g (j-1)
  refine ⟨rename f (p.freshVar+1) p,h,fun x => renameSat _ _ _ _ _ ?_⟩
  intro j hj
  by_cases e : j=i <;> simp [f,h,upd,e] <;> omega

theorem binAny (g : Nat → M.D) (p : FOFormula) (i j : Nat) :
    Bin M (fun x y => sat M (upd (upd g i x) j y) p) := by
  let f := fun k => if k=j then 1 else if k=i then 0 else k+2
  let h := fun k => g (k-2)
  refine ⟨rename f (p.freshVar+2) p,h,fun x y => renameSat _ _ _ _ _ ?_⟩
  intro k hk
  by_cases e : k=j
  · simp [f,upd,e]
  · by_cases d : k=i
    · subst k; simp [f,h,upd,e]
    · simp [f,h,upd,e,d]; omega

theorem imageFive (em : EM) (m : Models M ZFAx) : Image M := by
  rintro a R ⟨p,g,h⟩ single
  let f := fun k => if k=0 then 3 else if k=1 then 2 else k+4
  let q := FOFormula.and (.mem 3 0) (rename f (p.freshVar+5) p)
  let v := fun k => if k=0 then a else g (k-4)
  have eqv (x y : M.D) : rel M v q x y ↔ (M.E x a ∧ R x y) := by
    have body (i : M.D) :
        sat M (upd (upd (upd v 3 x) 2 y) 1 i) q ↔ M.E x a ∧ R x y := by
      have ren : sat M (upd (upd (upd v 3 x) 2 y) 1 i) (rename f (p.freshVar+5) p) ↔ R x y := by
        refine Iff.trans (renameSat _ _ _ _ _ ?_) (h x y)
        intro k hk
        by_cases e : k=0
        · subst k; simp [f,upd]
        by_cases d : k=1
        · subst k; simp [f,upd]
        simp [f,upd,e,d,v]
        omega
      simp only [q,sat,conj em]
      exact and_congr Iff.rfl ren
    exact ⟨fun r => (body M.d).mp (r M.d),fun r i => (body i).mpr r⟩
  have total : ∀ x, ∃ b, ∀ y, rel M v q x y → y=b := by
    intro x
    cases em (∃ b, rel M v q x b) with
    | inl z =>
      obtain ⟨b,hb⟩ := z
      have hb' := (eqv x b).mp hb
      exact ⟨b,fun y hy => single x hb'.1 y b ((eqv x y).mp hy).2 hb'.2⟩
    | inr z => exact ⟨M.d,fun y hy => False.elim (z ⟨y,hy⟩)⟩
  obtain ⟨b,hb⟩ := (repMeaning em v q).mp (m _ (.rep q) v) total
  refine ⟨b,fun y => (hb y).trans ?_⟩
  exact ⟨fun ⟨x,_,r⟩ => ⟨x,(eqv x y).mp r⟩, fun ⟨x,e,r⟩ => ⟨x,e,(eqv x y).mpr ⟨e,r⟩⟩⟩

theorem Image.sep (im : Image M) (em : EM) : Separate M := by
  rintro a P ⟨p,g,h⟩
  have r : Bin M (fun x y => x=y ∧ P x) := by
    let f := fun k => if k=0 then 0 else k+2
    let v := fun k => g (k-2)
    refine ⟨.and (.eq 0 1) (rename f (p.freshVar+2) p),v,fun x y => ?_⟩
    have ren : sat M (upd (upd v 0 x) 1 y) (rename f (p.freshVar+2) p) ↔ P x := by
      refine Iff.trans (renameSat _ _ _ _ _ ?_) (h x)
      intro k hk
      by_cases e : k=0 <;> simp [upd,v,f,e] <;> omega
    simp only [sat,conj em]
    exact and_congr Iff.rfl ren
  obtain ⟨b,hb⟩ := im a _ r (fun _ _ _ _ e d => e.1.symm.trans d.1)
  refine ⟨b,fun y => (hb y).trans ?_⟩
  exact ⟨fun ⟨x,e,d,z⟩ => d ▸ And.intro e z,fun ⟨e,z⟩ => ⟨y,e,rfl,z⟩⟩

/- A semantic context represents varying assignments using a finite stock
   of names. Extending the stock compiles a quantifier. -/
structure Ctx (M : Str) where
  X : Type
  val : X → Nat → M.D
  n : Nat

def base (M : Str) (n : Nat) : Ctx M := ⟨Nat → M.D,id,n⟩
def Ctx.more (C : Ctx M) : Ctx M :=
  ⟨C.X × M.D,fun z => upd (C.val z.1) C.n z.2,C.n+1⟩

def Term (C : Ctx M) (t : C.X → M.D) :=
  ∃ i, i < C.n ∧ ∀ z, C.val z i = t z

def Form (C : Ctx M) (P : C.X → Prop) :=
  ∃ p, ∀ z, sat M (C.val z) p ↔ P z

variable {C : Ctx M} {t u : C.X → M.D} {P Q : C.X → Prop}

theorem Term.slot {n i : Nat} (h : i<n) : Term (base M n) (fun g => g i) := ⟨i,h,fun _ => rfl⟩
theorem Term.last : Term C.more (fun z => z.2) := ⟨C.n,Nat.lt_succ_self _,by intro z; simp [Ctx.more,upd]⟩
theorem Term.wk (a : Term C t) : Term C.more (fun z => t z.1) := by
  obtain ⟨i,h,e⟩ := a
  exact ⟨i,Nat.lt_succ_of_lt h,fun z => by simp [Ctx.more,upd,Nat.ne_of_lt h,e]⟩

theorem Form.eq (a : Term C t) (b : Term C u) : Form C (fun z => t z=u z) := by
  obtain ⟨i,_,e⟩ := a
  obtain ⟨j,_,f⟩ := b
  exact ⟨.eq i j,fun z => by simp [sat,e,f]⟩

theorem Form.mem (a : Term C t) (b : Term C u) : Form C (fun z => M.E (t z) (u z)) := by
  obtain ⟨i,_,e⟩ := a
  obtain ⟨j,_,f⟩ := b
  exact ⟨.mem i j,fun z => by simp [sat,e,f]⟩

theorem Form.neg (a : Form C P) : Form C (fun z => ¬P z) := by
  obtain ⟨p,h⟩ := a
  exact ⟨.not p,fun z => by simp only [sat,h]⟩

theorem Form.imp (a : Form C P) (b : Form C Q) : Form C (fun z => P z → Q z) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨.imp p q,fun z => by simp only [sat,h,k]⟩

theorem Form.and (em : EM) (a : Form C P) (b : Form C Q) : Form C (fun z => P z ∧ Q z) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨.and p q,fun z => by simp only [sat,conj em,h,k]⟩

theorem Form.iff (em : EM) (a : Form C P) (b : Form C Q) : Form C (fun z => P z ↔ Q z) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨.iff p q,fun z => by simp only [sat,conj em,h,k,bi]⟩

theorem Form.or (em : EM) (a : Form C P) (b : Form C Q) : Form C (fun z => P z ∨ Q z) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  refine ⟨.or p q,fun z => ?_⟩
  simp only [sat,h,k]
  exact ⟨fun f => (em (P z)).elim Or.inl (fun np => Or.inr (f np)),
    fun d np => d.elim (fun p => False.elim (np p)) id⟩

theorem Form.all {R : C.X → M.D → Prop} (a : Form C.more (fun z => R z.1 z.2)) :
    Form C (fun z => ∀ x, R z x) := by
  obtain ⟨p,h⟩ := a
  exact ⟨.all C.n p,fun z => forall_congr' (fun x => h (z,x))⟩

theorem Form.ex (em : EM) {R : C.X → M.D → Prop} (a : Form C.more (fun z => R z.1 z.2)) :
    Form C (fun z => ∃ x, R z x) := by
  obtain ⟨p,h⟩ := a
  exact ⟨.ex C.n p,fun z => (someVal em _).trans (exists_congr (fun x => h (z,x)))⟩

theorem Form.un {n} {R : (Nat → M.D) → Prop} (a : Form (base M n) R) (g : Nat → M.D) :
    Un M (fun x => R (upd g 0 x)) := by
  obtain ⟨p,h⟩ := a
  exact ⟨p,g,fun x => h _⟩

theorem Form.bin {n} {R : (Nat → M.D) → Prop} (a : Form (base M n) R) (g : Nat → M.D) :
    Bin M (fun x y => R (upd (upd g 0 x) 1 y)) := by
  obtain ⟨p,h⟩ := a
  exact ⟨p,g,fun x y => h _⟩

#print axioms imageFive
#print axioms Image.sep
end Hier
