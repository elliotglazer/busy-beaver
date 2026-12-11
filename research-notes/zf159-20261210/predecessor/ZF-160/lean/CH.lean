/- Restore an unpointed pure hull for each chosen theorem binder including the empty case.
   Clauses are phrased semantically in a marked region of a symmetric frame. -/
import CF
namespace Chime

variable {W : Type} {f : Frame W}

def Pure.notF (p : Pure) : Pure := .imp p .bot
def Pure.con (p q : Pure) : Pure := (p.imp q.notF).notF
def Pure.pos (i : Nat) (p : Pure) : Pure := (Pure.box i p.notF).notF

theorem evCon (l : Laws f) (w : W) (p q : Pure) :
    ev f (p.con q).form w ↔ ev f p.form w ∧ ev f q.form w := by
  constructor
  · intro h
    exact ⟨l.dne _ _ (fun k => h (fun a _ => k a)), l.dne _ _ (fun k => h (fun _ b => k b))⟩
  · intro h k; exact k h.1 h.2

theorem evPos (l : Laws f) (w : W) (x : Nat) (p : Pure) :
    ev f (p.pos x).form w ↔ ∃ v, f.r x w v ∧ ev f p.form v := by
  constructor
  · intro h
    apply l.dne (.dia x p.form)
    intro k
    exact h (fun u r s => k ⟨u,r,s⟩)
  · rintro ⟨u,r,s⟩ k; exact k u r s

def Pure.b (p : Pure) (x c : Nat) : Pure :=
  .box x (p.imp ((p.con (.mem x c)).pos x))

def Pure.u (x y c : Nat) : Pure :=
  .box c (.imp (.mem c y) (.mem c x))

def Pure.require (p : Pure) (x y c : Nat) : Pure :=
  .box x (.imp (.mem x c) ((p.con (.box y ((Pure.u x y c).imp (p.b x c)))).pos y))

def Pure.hull (p : Pure) (x y c : Nat) : Pure :=
  ((p.b x c).con (p.require x y c)).pos c

def Hull (f : Frame W) (p : W → Prop) (x y c : Nat) (w : W) :=
  ∃ v, f.r c w v ∧ B f x c p v ∧ P f x y c p v

theorem evB (l : Laws f) (w : W) (p : Pure) (x c : Nat) :
    ev f (p.b x c).form w ↔ B f x c (ev f p.form) w := by
  simp only [Pure.b,Pure.form,ev,evPos l,evCon l,B]

theorem evP (l : Laws f) (w : W) (p : Pure) (x y c : Nat) :
    ev f (p.require x y c).form w ↔ P f x y c (ev f p.form) w := by
  simp only [Pure.require,Pure.u,Pure.form,ev,evPos l,evCon l,evB l,P,U]

theorem evHull (l : Laws f) (w : W) (p : Pure) (x y c : Nat) :
    ev f (p.hull x y c).form w ↔ Hull f (ev f p.form) x y c w := by
  simp only [Pure.hull,evPos l,evCon l,evB l,evP l,Hull]

theorem safeMove (l : Laws f) {a b i w v} (si : Safe l a b i) (r : f.r i w v) (m : f.m a b w) :
    f.m a b v := (vm l si.1 si.2.1 si.2.2 r).mp m

theorem vac (l : Laws f) {a b i w v} (p : Pure) (ok : p.ok) (nf : p.noFree i)
    (sp : p.safe l a b) (si : Safe l a b i) (r : f.r i w v) (m : f.m a b w) :
    ev f p.form w → ev f p.form v := vacuity l a b p i ok nf sp si.2.1 si.2.2 r m (si.1 _)

theorem diaNow (l : Laws f) {a b i w} (p : Pure) (ok : p.ok) (sp : p.safe l a b)
    (si : Safe l a b i) (m : f.m a b w) (h : ev f p.form w) :
    ∃ v, f.r i w v ∧ ev f p.form v := by
  apply l.dne (.dia i p.form)
  intro bad
  have neg := T l p.notF ⟨ok,True.intro⟩ ⟨sp,True.intro⟩ si w m (fun t rt ht => bad ⟨t,rt,ht⟩)
  exact neg h


end Chime
