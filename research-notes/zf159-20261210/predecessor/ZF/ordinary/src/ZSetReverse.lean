import ZSetOrdinary
open OrdinaryReview ConjectureMachines ConjectureMachines.Zf173.Logic ConjectureMachines.Semantics.Zf173
namespace Hier
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {M : Str}

theorem openRows (m : Models M ZFSentence) : Models M ZFRow := by
  intro p h g
  apply closedSat p p.freshVar g g (fun _ _ _ => rfl)
  exact m _ (.closeRow h) g

private theorem absent (p : FOFormula) {i} (le : p.freshVar ≤ i) :
    p.usesVar i = false := FOFormula.usesVar_of_ge_freshVar _ le

theorem sepOfRows (em : EM) (m : Models M ZFRow) : Separate M := by
  rintro d P ⟨p,g,h⟩
  let a := p.freshVar+2
  let b := a+1
  let v := upd g a d
  have ia : 0 ≠ a := by unfold a; omega
  have ba : b ≠ a := by unfold b; omega
  have bi : b ≠ 0 := by unfold b; omega
  have pb : p.usesVar b = false := absent p (by unfold b a; omega)
  have pa : p.usesVar a = false := absent p (by unfold a; omega)
  have eqv (x) : sat M (upd v 0 x) p ↔ P x := by
    refine Iff.trans (agree p ?_) (h x)
    intro i hi
    have ne : i ≠ a := by intro e; subst i; rw [pa] at hi; cases hi
    simp [v,upd,ne]
  have z := (sepSat em v p a 0 b ia ba bi pb).mp (m _ (.sep p a 0 b ia ba bi pb) v)
  have vd : v a=d := by simp [v,upd]
  simpa only [vd,eqv] using z

theorem imageOfRows (em : EM) (m : Models M ZFRow) : Image M := by
  rintro d R ⟨p,g,h⟩ one
  have dom : Un M (fun x => ∃ y, R x y) := by
    refine ⟨.ex 1 p,g,fun x => ?_⟩
    exact (someVal em _).trans (exists_congr (h x))
  obtain ⟨s,hs⟩ := sepOfRows em m d _ dom
  let a := p.freshVar+2
  let k := a+1
  let b := a+2
  let v := upd g a s
  have ha : 2 ≤ a := by unfold a; omega
  have hk : k=a+1 := rfl
  have hb : b=a+2 := rfl
  have pk : p.usesVar k = false := absent p (by unfold k a; omega)
  have pb : p.usesVar b = false := absent p (by unfold b a; omega)
  have pa : p.usesVar a = false := absent p (by unfold a; omega)
  have row : ZFRow (repRow p a 0 1 k b) :=
    .rep p a 0 1 k b (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) pk pb
  have z := (repSat em v p a 0 1 k b (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) pk pb).mp (m _ row v)
  have eqv (x y) : sat M (upd (upd v 0 x) 1 y) p ↔ R x y := by
    refine Iff.trans (agree p ?_) (h x y)
    intro i hi
    have ne : i ≠ a := by intro e; subst i; rw [pa] at hi; cases hi
    simp [v,upd,ne]
  have vs : v a=s := by simp [v,upd]
  simp only [vs,eqv] at z
  have total : ∀ x, M.E x s → ∃ u, ∀ y, R x y ↔ y=u := by
    intro x hx
    obtain ⟨xd,u,ru⟩ := (hs x).mp hx
    exact ⟨u,fun y => ⟨fun ry => one x xd y u ry ru,fun e => e.symm ▸ ru⟩⟩
  obtain ⟨q,hq⟩ := z total
  exact ⟨q,fun y => (hq y).trans
    ⟨fun ⟨x,hx,r⟩ => ⟨x,((hs x).mp hx).1,r⟩,
     fun ⟨x,hx,r⟩ => ⟨x,(hs x).mpr ⟨hx,y,r⟩,r⟩⟩⟩

theorem ordinaryOfSentences (em : EM) (m : Models M ZFSentence) : Ordinary M := by
  have h := openRows m
  let v := fun (x y : M.D) (i : Nat) => if i=0 then x else y
  exact ⟨⟨em,fun x y => (extMeaning em (v x y)).mp (h _ .ext _),imageOfRows em h,
      (emptySat em (fun _ => M.d)).mp (h _ .empty _),
      fun x y => (pairSat em (v x y)).mp (h _ .pair _),
      fun x => (uniSat em (fun _ => x)).mp (h _ .union _),
      fun x => (powerSat em (fun _ => x)).mp (h _ .power _)⟩,
    fun x => (foundationSat em (fun _ => x)).mp (h _ .foundation _),
    (infSat em (fun _ => M.d)).mp (h _ .infinity _)⟩

/- Reverse the graph construction. Ordinary successor indexes the graph,
   and singleton is now the output operation. -/
def RGood (M : Str) (e a g : M.D) :=
  (∀ v, At M g e v → v=a) ∧
  (∀ i s v, Add M i i s → At M g s v → ∃ u, At M g i u ∧ Sing M u v)
def RVal (M : Str) (e a i v : M.D) := ∃ g, RGood M e a g ∧ At M g i v
def RKey (M : Str) (e a i v : M.D) :=
  RVal M e a i v ∧ ∀ u, RVal M e a i u → u=v

theorem Form.rgood {C : Ctx M} {t u v : C.X → M.D} (em : EM)
    (a : Term C t) (b : Term C u) (c : Term C v) :
    Form C (fun z => RGood M (t z) (u z) (v z)) := by
  unfold RGood
  repeat' first | apply Form.atF em | apply Form.sing em | apply Form.add em | logicDef em | termDef

theorem Form.rval {C : Ctx M} {t u v w : C.X → M.D} (em : EM)
    (a : Term C t) (b : Term C u) (c : Term C v) (d : Term C w) :
    Form C (fun z => RVal M (t z) (u z) (v z) (w z)) := by
  unfold RVal
  repeat' first | apply Form.rgood em | apply Form.atF em | logicDef em | termDef

theorem rkeyBin (em : EM) (e a : M.D) : Bin M (RKey M e a) := by
  have f : Form (base M 4) (fun g => RKey M (g 2) (g 3) (g 0) (g 1)) := by
    unfold RKey
    repeat' first | apply Form.rval em | logicDef em | termDef
  exact f.bin (fun i => if i=2 then e else a)

variable {a e i j s v y : M.D}

theorem Add.neZero (h : Add M i i s) (he : Empty M e) : s ≠ e :=
  fun d => he i (d ▸ (h i).mpr (.inr rfl))

theorem Ordinary.succInj (b : Ordinary M) (u : Add M i i s) (v : Add M j j s) : i=j := by
  have l := (v i).mp ((u i).mpr (.inr rfl))
  have r := (u j).mp ((v j).mpr (.inr rfl))
  rcases l with l|l
  · rcases r with r|r
    · obtain ⟨p,hp⟩ := b.pair i j
      have ei := (hp i).mpr (.inl rfl)
      have ej := (hp j).mpr (.inr rfl)
      obtain ⟨x,hx,h⟩ := b.foundation p ⟨i,ei⟩
      rcases (hp x).mp hx with rfl|rfl
      · exact False.elim (h _ r ej)
      · exact False.elim (h _ l ei)
    · exact r.symm
  · exact l

theorem Ordinary.start (b : Ordinary M) (he : Empty M e) (a : M.D) : RKey M e a e a := by
  refine ⟨?_,?_⟩
  · obtain ⟨p,hp⟩ := b.toBasic.kp e a
    obtain ⟨g,hg⟩ := b.toBasic.sing p
    have one {i v} (z : At M g i v) : i=e ∧ v=a := by
      obtain ⟨q,hq,h⟩ := z
      have d := (hg q).mp hq
      subst q
      exact h.inj hp
    refine ⟨g,⟨fun _ z => (one z).2,?_⟩,p,(hg p).mpr rfl,hp⟩
    exact fun _ _ _ hs z => False.elim (hs.neZero he (one z).1)
  · exact fun _ ⟨_,good,z⟩ => good.1 _ z

theorem Ordinary.next (b : Ordinary M) (he : Empty M e) (hi : Add M i i s)
    (h : RKey M e a i v) (hj : Sing M v y) : RKey M e a s y := by
  refine ⟨?_,?_⟩
  · obtain ⟨g,good,z⟩ := h.1
    obtain ⟨p,hp⟩ := b.toBasic.kp s y
    obtain ⟨k,hk⟩ := b.toBasic.add g p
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
      · have d := b.succInj hjt hi
        subst j
        exact ⟨v,keep z,hj⟩
  · rintro w ⟨g,good,z⟩
    obtain ⟨u,hu,add⟩ := good.2 _ _ _ hi z
    have d := h.2 u ⟨g,good,hu⟩
    subst u
    exact b.ext _ _ (fun t => (add t).trans (hj t).symm)

theorem Ordinary.sInf (b : Ordinary M) : SInf M := by
  intro a
  obtain ⟨j,⟨e,he,ej⟩,step⟩ := b.infinity
  obtain ⟨d,hd⟩ := b.image j _ (rkeyBin b.em e a) (fun _ _ _ _ h k => k.2 _ h.1)
  refine ⟨d,(hd a).mpr ⟨e,ej,b.start he a⟩,?_⟩
  intro v hv
  obtain ⟨i,hi,key⟩ := (hd v).mp hv
  obtain ⟨s,add,hs⟩ := step i hi
  obtain ⟨y,sing⟩ := b.toBasic.sing v
  exact ⟨y,(hd y).mpr ⟨s,hs,b.next he add key sing⟩,sing⟩

theorem Ordinary.five (b : Ordinary M) : Models M ZFAx := by
  intro p h g
  cases h with
  | ext => exact (extMeaning b.em g).mpr (b.ext _ _)
  | inf => exact (infMeaning b.em g).mpr (b.sInf _)
  | pow =>
    obtain ⟨p,hp⟩ := b.pow (g 0)
    exact (powMeaning b.em g).mpr ⟨p,fun x => (hp x).mpr⟩
  | uni =>
    obtain ⟨u,hu⟩ := b.uni (g 0)
    exact (uniMeaning b.em g).mpr ⟨u,fun x => (hu x).mpr⟩
  | rep p =>
    apply (repMeaning b.em g p).mpr
    intro one
    have definable : Bin M (rel M g p) := binAny g (.all 1 p) 3 2
    apply b.image _ _ definable
    intro x _ y z hy hz
    obtain ⟨_,h⟩ := one x
    exact (h y hy).trans (h z hz).symm

theorem ordinaryModel_to_five (em : EM) (m : Models M ZFSentence) : Models M ZFAx :=
  (ordinaryOfSentences em m).five

theorem ordinaryRefutation_iff_five (em : EM) :
    ND ZFSentence [] .bot ↔ ND ZFAx [] .bot := by
  refine ⟨ordinaryRefutation_to_five em,fun h => (em _).resolve_right ?_⟩
  intro c
  obtain ⟨M,m⟩ := (consistency_iff_model em ZFSentence).mp c
  exact (consistency_iff_model em ZFAx).mpr ⟨M,ordinaryModel_to_five em m⟩ h

theorem ordinaryRefutation_iff_numerical (em : EM) :
    ND ZFSentence [] .bot ↔ ZFInconsistent :=
  (ordinaryRefutation_iff_five em).trans Sail.five

#print axioms ordinaryOfSentences
#print axioms Ordinary.sInf
#print axioms ordinaryModel_to_five
#print axioms ordinaryRefutation_iff_five
#print axioms ordinaryRefutation_iff_numerical
end Hier
