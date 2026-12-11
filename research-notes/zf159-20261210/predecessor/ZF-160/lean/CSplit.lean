import CH

namespace Chime
variable {W : Type} {f : Frame W}
set_option maxHeartbeats 1200000

structure Names (l : Laws f) (a b n : Nat) : Prop where
  ga : Good l a
  gb : Good l b
  gn : Good l n
  ab : a ≠ b
  an : a ≠ n
  bn : b ≠ n

def Mark (f : Frame W) (a b n : Nat) (w : W) := f.m a b w ∧ ¬f.m a n w

/-- Start with any three distinct theorem labels. The first witness may be
    inactive. Transfer its seed to a theorem label, then take an empty witness. -/
theorem seeds (l : Laws f) {a b n : Nat} (h : Names l a b n) (w : W) :
    ∃ c v t u s, f.r c w v ∧ f.r a v t ∧ f.r b t u ∧ f.r n u s ∧ Mark f a b n s := by
  obtain ⟨c,hc,dc⟩ := l.rich .bot (a+b+n)
  obtain ⟨v,r,o,ro,bo,_⟩ := l.raw c a a (by omega) (by omega) w
  have vc : ¬ev f (l.form c) v := fun e => (dc v).mp e
  obtain ⟨t,rt,_,ma⟩ := bo v (l.sym ro) vc
  obtain ⟨u,ru,ec⟩ := copy l c b ma
  have mu : f.m a b u := fw l false (by omega : a ≠ c) h.ab ec
    ((vm l h.gb (Ne.symm h.ab) (by omega) ru).mp ma)
  obtain ⟨s,rs,g,rg,_,ps,_⟩ := l.raw n a a (Ne.symm h.an) (Ne.symm h.an) u
  refine ⟨c,v,t,u,s,r,rt,ru,rs,(vm l h.gn (Ne.symm h.an) (Ne.symm h.bn) rs).mp mu,?_⟩
  intro ms
  obtain ⟨z,_,nz,_⟩ := ps s (l.sym rg) ms
  exact nz (h.gn z)

def Pure.allInc (p : Pure) (x a : Nat) := Pure.box x (p.imp (.mem a x))
def Pure.slice (p : Pure) (x a : Nat) := p.con ((Pure.mem a x).imp (p.allInc x a))

theorem reduceSlice (l : Laws f) (p : Pure) (x a : Nat) (w : W) :
    ev f (p.slice x a).form w ↔
      ev f p.form w ∧ (f.m a x w → ev f (p.allInc x a).form w) :=
  evCon l w _ _

theorem hasGap (l : Laws f) {a b n x w} (h : Names l a b n) (p : Pure) (ok : p.ok) (sp : p.safe l a b)
    (sx : Safe l a b x) (xn : x ≠ n) (mw : Mark f a b n w) :
    ∃ v, f.r x w v ∧ ¬ev f (p.slice x a).form v := by
  apply l.dne (.dia x (.neg (p.slice x a).form))
  intro all
  have each : ∀ t, f.r x w t → ev f (p.slice x a).form t :=
    fun t rt => l.dne _ _ (fun nott => all ⟨t,rt,nott⟩)
  obtain ⟨r,rr,er⟩ := copy l b x mw.1
  have mr : f.m a x r := fw l false h.ab (Ne.symm sx.2.1) er (safeMove l sx rr mw.1)
  have qr := ((reduceSlice l p x a r).mp (each r rr)).2 mr
  have inc : ev f (p.allInc x a).form w :=
    ref_raw l (p.allInc x a).form x w (sx.1 w) sx.2.1 sx.2.2 mw.1 (by
      intro t rt
      exact vac l (p.allInc x a) (by exact ⟨by assumption,Ne.symm sx.2.1⟩)
        (Or.inl rfl) (by exact ⟨sx,by assumption,True.intro⟩) sx rt mw.1
        (vac l (p.allInc x a) ⟨by assumption,Ne.symm sx.2.1⟩
          (Or.inl rfl) ⟨sx,by assumption,True.intro⟩ sx (l.sym rr) (safeMove l sx rr mw.1) qr))
  obtain ⟨u,ru,eu⟩ := copy l n x mw.1
  have pm := ((reduceSlice l p x a u).mp (each u ru)).1
  have mu : f.m a x u := inc u ru pm
  have nn : f.m a n u := (bilateral l false h.an (Ne.symm sx.2.1) eu
    (h.gn u) (Ne.symm h.an) (Ne.symm h.bn) (safeMove l sx ru mw.1)).mpr mu
  exact mw.2 ((vm l sx.1 sx.2.1 xn ru).mpr nn)

theorem hits (l : Laws f) {a b x w} (p : Pure) (ok : p.ok) (sp : p.safe l a b)
    (sx : Safe l a b x) (mw : f.m a b w)
    (hit : ∃ v, f.r x w v ∧ ev f p.form v) :
    ∃ v, f.r x w v ∧ ev f (p.slice x a).form v := by
  apply l.dne (.dia x (p.slice x a).form)
  intro fail
  have inc : ev f (p.allInc x a).form w := by
    intro t rt pt
    apply l.dne (.mem a x)
    intro mt
    exact fail ⟨t,rt,(reduceSlice l p x a t).mpr ⟨pt,fun m => (mt m).elim⟩⟩
  obtain ⟨v,r,pv⟩ := hit
  have qv := vac l (p.allInc x a) ⟨ok,Ne.symm sx.2.1⟩ (Or.inl rfl)
    ⟨sx,sp,True.intro⟩ sx r mw inc
  exact fail ⟨v,r,(reduceSlice l p x a v).mpr ⟨pv,fun _ => qv⟩⟩

#print axioms seeds
#print axioms hasGap
#print axioms hits
end Chime
