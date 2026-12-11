import ZSetRegular
open OrdinaryReview ConjectureMachines.Zf173.Logic ConjectureMachines.Semantics.Zf173
namespace Hier
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {M : Str}

/- A backward local check suffices. Good does not require that graph entries
   define a function. Only terminal values unique across all graphs are used. -/
def KP (M : Str) (x y p : M.D) := ∃ s t, Sing M x s ∧ Pair M x y t ∧ Pair M s t p
def At (M : Str) (g i v : M.D) := ∃ p, M.E p g ∧ KP M i v p
def Good (M : Str) (e g : M.D) :=
  (∀ v, At M g e v → v=e) ∧
  (∀ i s v, Sing M i s → At M g s v → ∃ u, At M g i u ∧ Add M u u v)
def Value (M : Str) (e i v : M.D) := ∃ g, Good M e g ∧ At M g i v
def Key (M : Str) (e i v : M.D) :=
  W M v ∧ Value M e i v ∧ ∀ u, Value M e i u → u=v

variable {C : Ctx M} {t u v : C.X → M.D}
theorem Form.kp (em : EM) (a : Term C t) (b : Term C u) (c : Term C v) :
    Form C (fun z => KP M (t z) (u z) (v z)) := by
  unfold KP
  repeat' first | apply Form.sing em | apply Form.pair em | logicDef em | termDef

theorem Form.atF (em : EM) (a : Term C t) (b : Term C u) (c : Term C v) :
    Form C (fun z => At M (t z) (u z) (v z)) := by
  unfold At
  repeat' first | apply Form.kp em | logicDef em | termDef

theorem Form.good (em : EM) (a : Term C t) (b : Term C u) :
    Form C (fun z => Good M (t z) (u z)) := by
  unfold Good
  repeat' first | apply Form.atF em | apply Form.sing em | apply Form.add em | logicDef em | termDef

theorem Form.value (em : EM) (a : Term C t) (b : Term C u) (c : Term C v) :
    Form C (fun z => Value M (t z) (u z) (v z)) := by
  unfold Value
  repeat' first | apply Form.good em | apply Form.atF em | logicDef em | termDef

theorem keyBin (em : EM) (e : M.D) : Bin M (Key M e) := by
  have f : Form (base M 3) (fun g => Key M (g 2) (g 0) (g 1)) := by
    unfold Key
    repeat' first | apply Form.w em | apply Form.value em | logicDef em | termDef
  exact f.bin (fun _ => e)

variable {x y p e i s v : M.D}

theorem Basic.kp (b : Basic M) (x y : M.D) : ∃ p, KP M x y p := by
  obtain ⟨s,hs⟩ := b.sing x
  obtain ⟨t,ht⟩ := b.pair x y
  obtain ⟨p,hp⟩ := b.pair s t
  exact ⟨p,s,t,hs,ht,hp⟩

theorem KP.left {a b} (h : KP M x y p) (k : KP M a b p) : x=a := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨u,v,hu,_,h'p⟩ := k
  apply (hu x).mp
  rcases (hp u).mp ((h'p u).mpr (.inl rfl)) with rfl|rfl
  · exact (hs x).mpr rfl
  · exact (ht x).mpr (.inl rfl)

theorem KP.rightCases {a b} (h : KP M x y p) (k : KP M a b p) : y=a ∨ y=b := by
  obtain ⟨s,t,_,ht,hp⟩ := h
  obtain ⟨u,v,hu,hv,h'p⟩ := k
  have e := (ht y).mpr (.inr rfl)
  rcases (h'p t).mp ((hp t).mpr (.inr rfl)) with rfl|rfl
  · exact .inl ((hu y).mp e)
  · exact (hv y).mp e

theorem KP.inj {a b} (h : KP M x y p) (k : KP M a b p) : x=a ∧ y=b := by
  have l := h.left k
  refine ⟨l,?_⟩
  rcases h.rightCases k with d|d
  · exact (k.rightCases h).elim (fun f => (d.trans l.symm).trans f.symm) Eq.symm
  · exact d

theorem Sing.neZero (h : Sing M i s) (he : Empty M e) : s ≠ e :=
  fun d => he i (d ▸ (h i).mpr rfl)

theorem Basic.keyZero (b : Basic M) (he : Empty M e) : Key M e e e := by
  refine ⟨b.zeroW he,?_,?_⟩
  · obtain ⟨p,hp⟩ := b.kp e e
    obtain ⟨g,hg⟩ := b.sing p
    have one {i v} (a : At M g i v) : i=e ∧ v=e := by
      obtain ⟨q,hq,h⟩ := a
      have d := (hg q).mp hq
      subst q
      exact h.inj hp
    refine ⟨g,⟨fun _ a => (one a).2,?_⟩,p,(hg p).mpr rfl,hp⟩
    exact fun _ _ _ hs a => False.elim (hs.neZero he (one a).1)
  · exact fun _ ⟨_,good,a⟩ => good.1 _ a

theorem Basic.keyNext (b : Basic M) (he : Empty M e) (hi : Sing M i s)
    (h : Key M e i v) (hj : Add M v v y) : Key M e s y := by
  refine ⟨b.addW h.1 hj,?_,?_⟩
  · obtain ⟨g,good,a⟩ := h.2.1
    obtain ⟨p,hp⟩ := b.kp s y
    obtain ⟨k,hk⟩ := b.add g p
    have keep {t w} : At M g t w → At M k t w :=
      fun ⟨q,hq,f⟩ => ⟨q,(hk q).mpr (.inl hq),f⟩
    have split {t w} : At M k t w → At M g t w ∨ (t=s ∧ w=y) := by
      rintro ⟨q,hq,f⟩
      rcases (hk q).mp hq with old|rfl
      · exact .inl ⟨q,old,f⟩
      · exact .inr (f.inj hp)
    refine ⟨k,⟨?_,?_⟩,p,(hk p).mpr (.inr rfl),hp⟩
    · exact fun w hw => (split hw).elim (good.1 w)
        (fun d => False.elim (hi.neZero he d.1.symm))
    · intro j t w hjt hw
      rcases split hw with old|⟨rfl,rfl⟩
      · obtain ⟨u,hu,add⟩ := good.2 _ _ _ hjt old
        exact ⟨u,keep hu,add⟩
      · have d := (hi j).mp ((hjt j).mpr rfl)
        subst j
        exact ⟨v,keep a,hj⟩
  · rintro w ⟨g,good,a⟩
    obtain ⟨u,hu,add⟩ := good.2 _ _ _ hi a
    have d := h.2.2 u ⟨g,good,hu⟩
    subst u
    exact b.ext _ _ (fun z => (add z).trans (hj z).symm)

/-- Partial image of one singleton-closed set under the unique W-values.
    This proof does not need ordinal or natural number recursion in the model. -/
theorem Basic.infinity (b : Basic M) (inf : SInf M) : ∃ j, W M j ∧ Ind M j := by
  obtain ⟨e,he⟩ := b.empty
  obtain ⟨d,hd,step⟩ := inf e
  obtain ⟨j,hj⟩ := b.image d _ (keyBin b.em e) (fun _ _ _ _ a c => c.2.2 _ a.2.1)
  refine ⟨j,b.closed ?_,⟨e,he,(hj e).mpr ⟨e,hd,b.keyZero he⟩⟩,?_⟩
  · intro v hv
    obtain ⟨_,_,key⟩ := (hj v).mp hv
    exact key.1
  · intro v hv
    obtain ⟨i,hi,key⟩ := (hj v).mp hv
    obtain ⟨s,hs,sing⟩ := step i hi
    obtain ⟨y,add⟩ := b.add v v
    exact ⟨y,add,(hj y).mpr ⟨s,hs,b.keyNext he sing key add⟩⟩

#print axioms keyBin
#print axioms Basic.infinity
end Hier
