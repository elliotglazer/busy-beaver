import ZSetCore
open OrdinaryReview ConjectureMachines.Zf173.Logic ConjectureMachines.Semantics.Zf173
namespace Hier
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {M : Str}
def Sub (M : Str) (a b : M.D) := ∀ x, M.E x a → M.E x b
def Empty (M : Str) (e : M.D) := ∀ x, ¬M.E x e
def Pair (M : Str) (a b p : M.D) := ∀ x, M.E x p ↔ x=a ∨ x=b
def Sing (M : Str) (a s : M.D) := ∀ x, M.E x s ↔ x=a
def Add (M : Str) (a x s : M.D) := ∀ z, M.E z s ↔ M.E z a ∨ z=x
def Uni (M : Str) (a u : M.D) := ∀ z, M.E z u ↔ ∃ t, M.E z t ∧ M.E t a
def Power (M : Str) (a p : M.D) := ∀ z, M.E z p ↔ Sub M z a
def Reg (M : Str) (a : M.D) := ∀ b, Sub M b a → (∃ x, M.E x b) →
  ∃ x, M.E x b ∧ ∀ z, M.E z x → ¬M.E z b
def Trans (M : Str) (a : M.D) := ∀ x, M.E x a → Sub M x a
def W (M : Str) (x : M.D) := ∃ a, Trans M a ∧ Reg M a ∧ M.E x a
def Least (M : Str) (x a : M.D) := M.E x a ∧ Trans M a ∧ ∀ b, M.E x b → Trans M b → Sub M a b
def Ind (M : Str) (a : M.D) := (∃ e, Empty M e ∧ M.E e a) ∧
  ∀ x, M.E x a → ∃ y, Add M x x y ∧ M.E y a

variable {C : Ctx M} {t u v : C.X → M.D}
theorem Form.sub (a : Term C t) (b : Term C u) : Form C (fun z => Sub M (t z) (u z)) := by
  unfold Sub
  apply Form.all
  apply Form.imp
  · exact Form.mem Term.last a.wk
  · exact Form.mem Term.last b.wk

theorem Form.trans (a : Term C t) : Form C (fun z => Trans M (t z)) := by
  unfold Trans
  apply Form.all
  apply Form.imp
  · apply Form.mem <;> first | exact Term.last | apply Term.wk; assumption
  · apply Form.sub <;> first | exact Term.last | apply Term.wk; assumption

theorem Term.slot1 {k i : Nat} (h : i<k) : Term (base M k).more (fun z => z.1 i) := (Term.slot h).wk
theorem Term.last1 : Term C.more.more (fun z => z.1.2) := Term.last.wk
theorem Term.slot2 {k i : Nat} (h : i<k) : Term (base M k).more.more (fun z => z.1.1 i) := (Term.slot h).wk.wk
theorem Term.last2 : Term C.more.more.more (fun z => z.1.1.2) := Term.last.wk.wk
theorem Term.wk2 (a : Term C t) : Term C.more.more (fun z => t z.1.1) := a.wk.wk
theorem Term.slot3 {k i : Nat} (h : i<k) : Term (base M k).more.more.more (fun z => z.1.1.1 i) := (Term.slot h).wk.wk.wk
theorem Term.last3 : Term C.more.more.more.more (fun z => z.1.1.1.2) := Term.last.wk.wk.wk
theorem Term.wk3 (a : Term C t) : Term C.more.more.more (fun z => t z.1.1.1) := a.wk.wk.wk
theorem Term.slot4 {k i : Nat} (h : i<k) : Term (base M k).more.more.more.more (fun z => z.1.1.1.1 i) := (Term.slot h).wk.wk.wk.wk
theorem Term.last4 : Term C.more.more.more.more.more (fun z => z.1.1.1.1.2) := Term.last.wk.wk.wk.wk
theorem Term.wk4 (a : Term C t) : Term C.more.more.more.more (fun z => t z.1.1.1.1) := a.wk.wk.wk.wk
theorem Term.slot5 {k i : Nat} (h : i<k) : Term (base M k).more.more.more.more.more (fun z => z.1.1.1.1.1 i) := (Term.slot h).wk.wk.wk.wk.wk
theorem Term.last5 : Term C.more.more.more.more.more.more (fun z => z.1.1.1.1.1.2) := Term.last.wk.wk.wk.wk.wk
theorem Term.wk5 (a : Term C t) : Term C.more.more.more.more.more (fun z => t z.1.1.1.1.1) := a.wk.wk.wk.wk.wk

macro "termDef" : tactic => `(tactic| first | assumption | apply Term.last | apply Term.wk | (apply Term.slot; decide) | (apply Term.slot1; decide) | apply Term.last1 | (apply Term.slot2; decide) | apply Term.last2 | apply Term.wk2 | (apply Term.slot3; decide) | apply Term.last3 | apply Term.wk3 | (apply Term.slot4; decide) | apply Term.last4 | apply Term.wk4 | (apply Term.slot5; decide) | apply Term.last5 | apply Term.wk5)

macro "logicDef" e:term : tactic => `(tactic|
  first | apply Form.iff $e | apply Form.and $e | apply Form.or $e | apply Form.neg
        | apply Form.imp | apply Form.all | apply Form.ex $e
        | apply Form.eq | apply Form.mem | apply Form.sub | apply Form.trans)

macro "basicDef" e:term : tactic => `(tactic|
  (repeat' first | logicDef $e | termDef))

theorem Form.reg (em : EM) (a : Term C t) : Form C (fun z => Reg M (t z)) := by
  unfold Reg
  basicDef em

theorem Form.w (em : EM) (a : Term C t) : Form C (fun z => W M (t z)) := by
  unfold W
  apply Form.ex em
  apply Form.and em
  · exact Form.trans Term.last
  apply Form.and em
  · exact Form.reg em Term.last
  exact Form.mem a.wk Term.last

theorem Form.least (em : EM) (a : Term C t) (b : Term C u) :
    Form C (fun z => Least M (t z) (u z)) := by
  unfold Least
  basicDef em

theorem Form.pair (em : EM) (a : Term C t) (b : Term C u) (c : Term C v) :
    Form C (fun z => Pair M (t z) (u z) (v z)) := by
  unfold Pair
  basicDef em

theorem Form.sing (em : EM) (a : Term C t) (b : Term C u) :
    Form C (fun z => Sing M (t z) (u z)) := by
  unfold Sing
  basicDef em

theorem Form.add (em : EM) (a : Term C t) (b : Term C u) (c : Term C v) :
    Form C (fun z => Add M (t z) (u z) (v z)) := by
  unfold Add
  basicDef em

structure Basic (M : Str) : Prop where
  em : EM
  ext : ∀ a b, (∀ z, M.E z a ↔ M.E z b) → a=b
  image : Image M
  empty : ∃ e, Empty M e
  pair : ∀ a b, ∃ p, Pair M a b p
  uni : ∀ a, ∃ u, Uni M a u
  pow : ∀ a, ∃ p, Power M a p

def SInf (M : Str) := ∀ a, ∃ b, M.E a b ∧ ∀ t, M.E t b → ∃ s, M.E s b ∧ Sing M t s

theorem Basic.sep (b : Basic M) : Separate M := b.image.sep b.em

theorem fiveInf (em : EM) (m : Models M ZFAx) : SInf M :=
  fun a => (infMeaning em (fun _ => a)).mp (m _ .inf _)

theorem basicFive (em : EM) (m : Models M ZFAx) : Basic M := by
  have im := imageFive em m
  have sep := im.sep em
  have empty : ∃ e, Empty M e := by
    have u : Un M (fun _ => False) := ⟨.bot,fun _ => M.d,fun _ => Iff.rfl⟩
    obtain ⟨e,h⟩ := sep M.d _ u
    exact ⟨e,fun x hx => ((h x).mp hx).2⟩
  have pow : ∀ a, ∃ p, Power M a p := by
    intro a
    obtain ⟨b,hb⟩ := (powMeaning em (fun _ => a)).mp (m _ .pow _)
    have f : Form (base M 2) (fun g => Sub M (g 0) (g 1)) := by basicDef em
    have u : Un M (fun x => Sub M x a) := f.un (fun _ => a)
    obtain ⟨p,hp⟩ := sep b _ u
    exact ⟨p,fun x => (hp x).trans ⟨And.right,fun h => ⟨hb x h,h⟩⟩⟩
  refine ⟨em,?_,im,empty,?_,?_,pow⟩
  · intro a b
    exact (extMeaning em (fun i => if i=0 then a else b)).mp (m _ .ext _)
  · intro a b
    obtain ⟨e,he⟩ := empty
    obtain ⟨_,hz,hz'⟩ := fiveInf em m e
    obtain ⟨s,_,hs⟩ := hz' e hz
    have ne : s ≠ e := fun h => he e (h ▸ (hs e).mpr rfl)
    obtain ⟨p,hp⟩ := pow s
    have ep := (hp e).mpr (fun x hx => False.elim (he x hx))
    have sp := (hp s).mpr (fun _ h => h)
    let R := fun x y => (x=e ∧ y=a) ∨ (x=s ∧ y=b)
    have f : Form (base M 6) (fun g =>
        (g 0=g 2 ∧ g 1=g 3) ∨ (g 0=g 4 ∧ g 1=g 5)) := by basicDef em
    have r : Bin M R := f.bin (fun i => if i=2 then e else if i=3 then a else if i=4 then s else b)
    have unique : ∀ x, M.E x p → ∀ y z, R x y → R x z → y=z := by
      rintro x _ y z (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨h,rfl⟩|⟨h,rfl⟩) <;>
        first | rfl | exact False.elim (ne h) | exact False.elim (ne h.symm)
    obtain ⟨d,hd⟩ := im p _ r unique
    refine ⟨d,fun x => (hd x).trans ⟨?_,?_⟩⟩
    · rintro ⟨_,_,h⟩
      exact h.elim (fun z => Or.inl z.2) (fun z => Or.inr z.2)
    · exact fun h => h.elim (fun z => ⟨e,ep,Or.inl ⟨rfl,z⟩⟩) (fun z => ⟨s,sp,Or.inr ⟨rfl,z⟩⟩)
  · intro a
    obtain ⟨b,hb⟩ := (uniMeaning em (fun _ => a)).mp (m _ .uni _)
    have f : Form (base M 2) (fun g => ∃ t, M.E (g 0) t ∧ M.E t (g 1)) := by basicDef em
    have u : Un M (fun x => ∃ t, M.E x t ∧ M.E t a) := f.un (fun _ => a)
    obtain ⟨p,hp⟩ := sep b _ u
    exact ⟨p,fun x => (hp x).trans ⟨And.right,fun h => ⟨hb x h,h⟩⟩⟩

theorem Basic.sing (b : Basic M) (x : M.D) : ∃ s, Sing M x s := by
  obtain ⟨p,h⟩ := b.pair x x
  exact ⟨p,fun z => (h z).trans ⟨fun d => d.elim id id,Or.inl⟩⟩

theorem Basic.add (b : Basic M) (a x : M.D) : ∃ s, Add M a x s := by
  obtain ⟨t,ht⟩ := b.sing x
  obtain ⟨p,hp⟩ := b.pair a t
  obtain ⟨s,hs⟩ := b.uni p
  refine ⟨s,fun z => (hs z).trans ⟨?_,?_⟩⟩
  · rintro ⟨u,h,k⟩
    rcases (hp u).mp k with rfl|rfl
    · exact Or.inl h
    · exact Or.inr ((ht _).mp h)
  · exact fun d => d.elim (fun h => ⟨a,h,(hp a).mpr (.inl rfl)⟩)
      (fun h => ⟨t,(ht z).mpr h,(hp t).mpr (.inr rfl)⟩)

#print axioms basicFive
end Hier
