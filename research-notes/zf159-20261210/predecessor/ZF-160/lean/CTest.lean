import CSplit
namespace Chime
variable {W : Type} {f : Frame W}
set_option maxHeartbeats 1300000

def AltP (f : Frame W) (x y c z : Nat) (p : W → Prop) (w : W) :=
  ∀ t, f.r x w t → f.m x c t → ∃ u, f.r y t u ∧ p u ∧
      ∀ s, f.r y u s → U f x y z s → B f x c p s

def Pure.alt (p : Pure) (x y c z : Nat) : Pure :=
  .box x (.imp (.mem x c) ((p.con (.box y ((Pure.u x y z).imp (p.b x c)))).pos y))

theorem evAlt (l : Laws f) (w : W) (p : Pure) (x y c z : Nat) :
    ev f (p.alt x y c z).form w ↔ AltP f x y c z (ev f p.form) w := by
  simp only [Pure.alt,Pure.u,Pure.form,ev,evPos l,evCon l,evB l,AltP,U]

def Off (l : Laws f) (c : Nat) (w : W) := ¬ev f (l.form c) w

def Maps (l : Laws f) (p : Pure) (c : Nat) :=
  ∀ w, ev f (l.form c) w ↔ ¬ev f p.form w

theorem mapOff (l : Laws f) {p c} (cc : Maps l p c) (w : W) :
    Off l c w ↔ ev f p.form w :=
  ⟨fun h => l.dne _ _ (fun np => h ((cc w).mpr np)), fun h cp => (cc w).mp cp h⟩

theorem fActive (l : Laws f) {p c z a b w u} (cc : Maps l p c)
    (ok : p.ok) (sp : p.safe l a b) (nz : p.noFree z)
    (sz : Safe l a b z) (r : f.r z w u) (mw : f.m a b w) (cw : ev f (l.form c) w) :
    ev f (l.form c) u :=
  (cc u).mpr (vac l p.notF ⟨ok,True.intro⟩ ⟨nz,True.intro⟩ ⟨sp,True.intro⟩ sz r mw ((cc w).mp cw))

theorem changeU (l : Laws f) {a b x y c z : Nat} {w : W} (p : Pure)
    (ok : p.ok) (sp : p.safe l a b) (nz : p.noFree z) (cc : Maps l p c)
    (sz : Safe l a b z) (ca : c ≠ a) (cb : c ≠ b) (cw : ev f (l.form c) w)
    (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z) (cz : c ≠ z)
    (mw : f.m a b w) (h : U f x y z w) : U f x y c w := by
  intro v r m
  obtain ⟨cv,mv⟩ := active l ca cb r cw mw
  have z0 : U f x y z v := vacuity l a b (Pure.u x y z) c ⟨Ne.symm yz,Ne.symm xz⟩
    (Or.inr ⟨⟨Ne.symm cz,yc⟩,⟨Ne.symm cz,xc⟩⟩) ⟨sz,True.intro,True.intro⟩ ca cb r mw cw h
  obtain ⟨t,s,e⟩ := copy l c z mv
  have mt := safeMove l sz s mv
  have ct := fActive l cc ok sp nz sz s mv cv
  have bx := bilateral l true xc xz e ct ca cb mt
  have by' := bilateral l true yc yz e ct ca cb mt
  exact (vm l sz.1 (Ne.symm cz) (Ne.symm xz) s).mpr (bx.mpr
    (z0 t s (by'.mp ((vm l sz.1 (Ne.symm cz) (Ne.symm yz) s).mp m))))

theorem carryHit (l : Laws f) {a b x c w} (p : Pure) (ok : p.ok) (sp : p.safe l a b)
    (sx : Safe l a b x) (xc : x ≠ c) (mw : f.m a b w)
    (hit : ∃ v, f.r x w v ∧ ev f p.form v ∧ f.m x c v) : B f x c (ev f p.form) w := by
  let g := p.con (.mem x c)
  have occ : ev f (g.pos x).form w := by
    obtain ⟨t,rt,pt,mt⟩ := hit
    exact (evPos l _ _ _).mpr ⟨t,rt,(evCon l _ _ _).mpr ⟨pt,mt⟩⟩
  intro u ru _
  have hn := vac l (g.pos x) (by simp [g,Pure.pos,Pure.con,Pure.notF,Pure.ok,ok,xc])
    ⟨Or.inl rfl,True.intro⟩
    (by simp [g,Pure.pos,Pure.con,Pure.notF,Pure.safe,sx,sp])
    sx ru mw occ
  obtain ⟨t,rt,gt⟩ := (evPos l _ _ _).mp hn
  exact ⟨t,rt,(evCon l _ _ _).mp gt⟩

theorem improveB (l : Laws f) {a b x c w} (p : Pure) (ok : p.ok) (sp : p.safe l a b)
    (sx : Safe l a b x) (xc : x ≠ c) (mw : f.m a b w) (cc : Maps l (p.slice x a) c)
    (b0 : B f x c (Off l c) w) : B f x c (ev f p.form) w := by
  intro t rt pt
  obtain ⟨d,rd,vd⟩ := hits l p ok sp sx mw ⟨t,rt,pt⟩
  obtain ⟨u,ru,ou,mu⟩ := b0 d rd ((mapOff l cc d).mpr vd)
  have pu := ((reduceSlice l p x a u).mp ((mapOff l cc u).mp ou)).1
  have h := carryHit l p ok sp sx xc (safeMove l sx rd mw) ⟨u,ru,pu,mu⟩
  have h0 := vac l (p.b x c) (by simp [Pure.pos,Pure.b,Pure.con,Pure.notF,Pure.ok,ok,xc])
    (Or.inl rfl)
    (by simp [Pure.pos,Pure.b,Pure.con,Pure.notF,Pure.safe,sx,sp])
    sx (l.sym rd) (safeMove l sx rd mw) ((evB l _ _ _ _).mpr h)
  exact (evB l w p x c).mp h0 t rt pt

theorem improveP (l : Laws f) {a b x y c z w} (p : Pure) (ok : p.ok) (sp : p.safe l a b)
    (nz : p.noFree z) (sx : Safe l a b x) (sy : Safe l a b y) (sz : Safe l a b z)
    (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z) (cz : c ≠ z)
    (ca : c ≠ a) (cb : c ≠ b) (mw : f.m a b w) (cc : Maps l (p.slice x a) c)
    (p0 : P f x y c (Off l c) w) : AltP f x y c z (ev f p.form) w := by
  intro t rt mt
  obtain ⟨u,ru,ou,h⟩ := p0 t rt mt
  refine ⟨u,ru,((reduceSlice l _ _ _ _).mp ((mapOff l cc u).mp ou)).1,?_⟩
  intro v rv uv
  have mv := safeMove l sy rv (safeMove l sy ru (safeMove l sx rt mw))
  apply (evB l _ _ _ _).mp
  apply l.dne
  intro no
  have reject : ¬B f x c (ev f p.form) v := fun bb => no ((evB l _ _ _ _).mpr bb)
  by_cases xy : x=y
  · exact reject (improveB l p ok sp sx xc mv cc (h v rv (by subst x;exact fun _ _ a => a)))
  have vv : f.m x c v := (vm l sy.1 (Ne.symm xy) yc rv).mp ((vm l sy.1 (Ne.symm xy) yc ru).mp mt)
  have cv : ev f (l.form c) v := by
    apply l.dne
    intro off
    have pv := ((reduceSlice l _ _ _ _).mp ((mapOff l cc v).mp off)).1
    obtain ⟨d,rd,e⟩ := t_raw l (p.con (.mem x c)).form x v (sx.1 v) sx.2.1 sx.2.2 mv ((evCon l _ _ _).mpr ⟨pv,vv⟩)
    exact reject (carryHit l p ok sp sx xc mv ⟨d,rd,(evCon l _ _ _).mp e⟩)
  have slok : (p.slice x a).ok := by
    simp [Pure.slice,Pure.con,Pure.allInc,Pure.notF,Pure.ok,ok,Ne.symm sx.2.1]
  have slsp : (p.slice x a).safe l a b := by
    simp [Pure.slice,Pure.con,Pure.allInc,Pure.notF,Pure.safe,sp,sx]
  have slnz : (p.slice x a).noFree z := by
    simp [Pure.slice,Pure.con,Pure.allInc,Pure.notF,Pure.noFree,nz,Ne.symm sz.2.1,xz]
  have cu := changeU l _ slok slsp slnz cc sz ca cb cv xc yc xz yz cz mv uv
  exact reject (improveB l p ok sp sx xc mv cc (h v rv cu))

#print axioms improveB
#print axioms improveP
#print axioms changeU
end Chime
