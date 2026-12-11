import ZSetInfinity
open OrdinaryReview ConjectureMachines.Zf173.Logic ConjectureMachines.Semantics.Zf173
namespace Hier
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {M : Str}

structure Ordinary (M : Str) : Prop extends Basic M where
  foundation : ∀ a, (∃ x, M.E x a) → ∃ x, M.E x a ∧ ∀ z, M.E z x → ¬M.E z a
  infinity : ∃ j, Ind M j

/- Restriction to any nonempty definable domain. -/
abbrev restrict (M : Str) (D : M.D → Prop) (d : Subtype D) : Str :=
  ⟨Subtype D,d,fun x y => M.E x.val y.val⟩

variable {D : M.D → Prop}
def lift (g : Nat → Subtype D) : Nat → M.D := fun i => (g i).val

theorem liftUpd (g : Nat → Subtype D) (i : Nat) (x : Subtype D) :
    lift (M:=M) (upd g i x) = upd (lift g) i x.val := by
  funext j
  by_cases h : j=i <;> simp [lift,upd,h]

def Guard (M : Str) (D : M.D → Prop) (w : Nat → FOFormula) :=
  ∀ i g, sat M g (w i) ↔ D (g i)

theorem guardW (em : EM) : ∃ w, Guard M (W M) w := by
  have f : Form (base M 1) (fun g => W M (g 0)) := Form.w em (Term.slot (by decide))
  obtain ⟨p,h⟩ := f
  refine ⟨fun i => rename (fun _ => i) (i+1) p,fun i g => ?_⟩
  exact (renameSat p _ _ g (fun _ => g i) (fun _ _ => ⟨Nat.lt_succ_self _,rfl⟩)).trans (h _)

theorem relativizeSat {w} (d : Subtype D) (hw : Guard M D w)
    (p : FOFormula) (g : Nat → Subtype D) :
    sat M (lift g) (p.relativize w) ↔ sat (restrict M D d) g p := by
  unfold Guard at hw
  induction p generalizing g with
  | bot => rfl
  | eq =>
    exact ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩
  | mem => rfl
  | imp p q ip iq => simp only [FOFormula.relativize,sat,ip,iq]
  | all i p ih =>
    simp only [FOFormula.relativize,sat,hw]
    constructor
    · intro h x
      apply (ih (upd g i x)).mp
      rw [liftUpd]
      exact h x.val (by simpa [upd] using x.property)
    · intro h x hx
      have dx : D x := by simpa [upd] using hx
      have a := (ih (upd g i ⟨x,dx⟩)).mpr (h ⟨x,dx⟩)
      rw [liftUpd] at a
      exact a

theorem restrictImage (em : EM) (im : Image M) {w} (d : Subtype D) (hw : Guard M D w)
    (down : ∀ {x y}, D x → M.E y x → D y)
    (closed : ∀ {a}, (∀ x, M.E x a → D x) → D a) : Image (restrict M D d) := by
  rintro a R ⟨p,g,hp⟩ single
  let q := p.relativize w
  let S := fun x y => D y ∧ sat M (upd (upd (lift g) 0 x) 1 y) q
  have defS : Bin M S := by
    refine ⟨.and (w 1) q,lift g,fun x y => ?_⟩
    simp only [sat,conj em,show ∀ i g, sat M g (w i) ↔ D (g i) from hw]
    exact Iff.rfl
  have iffS (x y : Subtype D) : S x.val y.val ↔ R x y := by
    have v := relativizeSat d hw p (upd (upd g 0 x) 1 y)
    rw [liftUpd,liftUpd] at v
    exact ⟨fun h => (hp x y).mp (v.mp h.2), fun h => ⟨y.property,v.mpr ((hp x y).mpr h)⟩⟩
  have uniq : ∀ x, M.E x a.val → ∀ y z, S x y → S x z → y=z := by
    intro x hx y z hy hz
    let X : Subtype D := ⟨x,down a.property hx⟩
    let Y : Subtype D := ⟨y,hy.1⟩
    let Z : Subtype D := ⟨z,hz.1⟩
    exact congrArg Subtype.val (single X hx Y Z ((iffS X Y).mp hy) ((iffS X Z).mp hz))
  obtain ⟨b,hb⟩ := im a.val S defS uniq
  have db : D b := closed (fun y hy => by
    obtain ⟨_,_,s⟩ := (hb y).mp hy
    exact s.1)
  refine ⟨⟨b,db⟩,fun y => (hb y.val).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,s⟩
    let X : Subtype D := ⟨x,down a.property hx⟩
    exact ⟨X,hx,(iffS X y).mp s⟩
  · exact fun ⟨x,hx,r⟩ => ⟨x.val,hx,(iffS x y).mpr r⟩

abbrev WD (M : Str) := Subtype (W M)
abbrev inner (M : Str) (d : WD M) := restrict M (W M) d

theorem innerSub (d a x : WD M) : Sub (inner M d) x a ↔ Sub M x.val a.val :=
  ⟨fun h z hz => h ⟨z,W.down x.property hz⟩ hz,fun h z => h z.val⟩

theorem innerBasic (b : Basic M) (d : WD M) : Basic (inner M d) := by
  obtain ⟨w,hw⟩ := guardW (M:=M) b.em
  refine ⟨b.em,?_,restrictImage b.em b.image d hw W.down b.closed,?_,?_,?_,?_⟩
  · intro a c h
    apply Subtype.ext
    apply b.ext
    exact fun z => ⟨fun hz => (h ⟨z,W.down a.property hz⟩).mp hz,
      fun hz => (h ⟨z,W.down c.property hz⟩).mpr hz⟩
  · obtain ⟨e,he⟩ := b.empty
    exact ⟨⟨e,b.zeroW he⟩,fun x => he x.val⟩
  · intro a c
    obtain ⟨p,hp⟩ := b.pair a.val c.val
    have wp : W M p := b.closed (fun x hx => by
      rcases (hp x).mp hx with e|e
      · exact e.symm ▸ a.property
      · exact e.symm ▸ c.property)
    refine ⟨⟨p,wp⟩,fun z => (hp z.val).trans ⟨?_,?_⟩⟩
    · exact fun h => h.imp Subtype.ext Subtype.ext
    · exact fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)
  · intro a
    obtain ⟨u,hu⟩ := b.uni a.val
    have wu : W M u := b.closed (fun x hx => by
      obtain ⟨y,hxy,hy⟩ := (hu x).mp hx
      exact W.down (W.down a.property hy) hxy)
    refine ⟨⟨u,wu⟩,fun z => (hu z.val).trans ⟨?_,?_⟩⟩
    · exact fun ⟨x,hz,hx⟩ => ⟨⟨x,W.down a.property hx⟩,hz,hx⟩
    · exact fun ⟨x,hz,hx⟩ => ⟨x.val,hz,hx⟩
  · intro a
    obtain ⟨p,hp⟩ := b.pow a.val
    have wp : W M p := b.closed (fun x hx =>
      b.closed (fun z hz => W.down a.property ((hp x).mp hx z hz)))
    exact ⟨⟨p,wp⟩,fun z => (hp z.val).trans (innerSub d a z).symm⟩

theorem innerOrdinary (b : Basic M) (inf : SInf M) (d : WD M) : Ordinary (inner M d) := by
  refine ⟨innerBasic b d,?_,?_⟩
  · rintro a ⟨x,hx⟩
    obtain ⟨y,hy,h⟩ := W.min a.property ⟨x.val,hx⟩
    exact ⟨⟨y,W.down a.property hy⟩,hy,fun z => h z.val⟩
  · obtain ⟨j,wj,⟨e,he,ej⟩,step⟩ := b.infinity inf
    refine ⟨⟨j,wj⟩,⟨⟨e,b.zeroW he⟩,fun x => he x.val,ej⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,yj⟩ := step x.val hx
    refine ⟨⟨y,wj.down yj⟩,fun z => (hy z.val).trans ⟨?_,?_⟩,yj⟩
    · exact fun h => h.imp id Subtype.ext
    · exact fun h => h.imp id (congrArg Subtype.val)

theorem ordinaryOfFive (em : EM) (m : Models M ZFAx) : ∃ N, Ordinary N := by
  have b := basicFive em m
  obtain ⟨e,h⟩ := b.empty
  exact ⟨_,innerOrdinary b (fiveInf em m) ⟨e,b.zeroW h⟩⟩

#print axioms relativizeSat
#print axioms restrictImage
#print axioms ordinaryOfFive
end Hier
