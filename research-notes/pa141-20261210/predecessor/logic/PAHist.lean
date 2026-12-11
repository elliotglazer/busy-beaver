module

public import PARecords

/-!
# Backward-closed histories

A history witnesses a particular output. There is no demand that the whole record
set be a function. A local condition on every link provides the predecessor link.
An instance can therefore be extended by one record, and every instance unfolds.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Space

variable (M : Space)

def Rule (A : M.U → Prop) (R : M.U → M.U → Prop) (g i j : M.U) :=
  M.Dom i ∧ M.Dom j ∧ ((M.Zero i ∧ A j) ∨
    ∃ p q, M.Next p i ∧ M.Link g p q ∧ R q j)

def Hist (A : M.U → Prop) (R : M.U → M.U → Prop) (x y : M.U) :=
  ∃ g, M.Link g x y ∧ ∀ i j, M.Link g i j → M.Rule A R g i j

def Sim (x y : M.U) := M.Hist M.Zero M.Next x y
def Plus (a x y : M.U) := M.Hist (M.Sim a) M.Next x y
def Times (a x y : M.U) := M.Hist M.Zero (fun r s => M.Plus r a s) x y

theorem df_hist {n : Nat} {x y : Env M n → M.U}
    {A : Env M n → M.U → Prop} {R : Env M n → M.U → M.U → Prop}
    (hx : Term x) (hy : Term y)
    (ha : DF (fun e : Env M (n+3) => A e.trim.trim.trim e.last))
    (hr : DF (fun e : Env M (n+5) => R e.trim.trim.trim.trim.trim e.last e.trim.trim.last)) :
    DF (fun e => M.Hist (A e) (R e) (x e) (y e)) := by
  unfold Hist Rule
  apply DF.ex
  apply DF.and (M.df_link .top hx.up hy.up)
  apply DF.all; apply DF.all
  apply DF.imp (M.df_link Term.top.up.up Term.top.up .top)
  apply DF.and (M.df_dom Term.top.up)
  apply DF.and (M.df_dom .top)
  apply DF.or ((M.df_zero Term.top.up).and ha)
  apply DF.ex; apply DF.ex
  exact (M.df_next Term.top.up Term.top.up.up.up).and
    ((M.df_link Term.top.up.up.up.up Term.top.up .top).and hr)

theorem df_sim : Def2 M M.Sim := by
  intro n x y hx hy
  exact M.df_hist (A := fun _ => M.Zero) (R := fun _ => M.Next) hx hy
    (M.df_zero .top) (M.df_next .top Term.top.up.up)

theorem df_plus : Def3 M M.Plus := by
  intro n a x y ha hx hy
  exact M.df_hist (A := fun e => M.Sim (a e)) (R := fun _ => M.Next) hx hy
    (M.df_sim ha.up.up.up .top) (M.df_next .top Term.top.up.up)

theorem df_times : Def3 M M.Times := by
  intro n a x y ha hx hy
  exact M.df_hist (A := fun _ => M.Zero) (R := fun e r s => M.Plus r (a e) s) hx hy
    (M.df_zero .top) (M.df_plus .top ha.up.up.up.up.up Term.top.up.up)

variable {M : Space} {A : M.U → Prop} {R : M.U → M.U → Prop} {g G i j x y z w : M.U}

theorem Rule.mono (h : M.Rule A R g i j) (incl : ∀ u v, M.Link g u v → M.Link G u v) :
    M.Rule A R G i j := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with hz | ⟨p,q,hn,hl,hr⟩
  · exact .inl hz
  exact .inr ⟨p,q,hn,incl p q hl,hr⟩

theorem Hist.dom (h : M.Hist A R x y) : M.Dom x ∧ M.Dom y := by
  obtain ⟨g,hg,hr⟩ := h
  have f := hr _ _ hg; exact ⟨f.1,f.2.1⟩

theorem Hist.unroll (h : M.Hist A R x y) :
    (M.Zero x ∧ A y) ∨ ∃ p q, M.Next p x ∧ M.Hist A R p q ∧ R q y := by
  obtain ⟨g,hg,hr⟩ := h
  rcases (hr _ _ hg).2.2 with hz | ⟨p,q,hn,hl,hs⟩
  · exact .inl hz
  exact .inr ⟨p,q,hn,⟨g,hl,hr⟩,hs⟩

theorem Hist.start (hx : M.Zero x) (hy : M.Dom y) (ha : A y) : M.Hist A R x y := by
  obtain ⟨e,he⟩ := M.empty
  obtain ⟨g,hg⟩ := M.grow e x y
  refine ⟨g,(hg _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro i j hl
  rcases (hg i j).mp hl with ⟨r,hr,_⟩ | ⟨rfl,rfl⟩
  · exact (he r hr).elim
  exact ⟨hx.dom,hy,.inl ⟨hx,ha⟩⟩

theorem Hist.append (h : M.Hist A R x y) (hn : M.Next x z) (hw : M.Dom w)
    (hs : R y w) : M.Hist A R z w := by
  have hz := h.dom.1.next hn
  obtain ⟨g,hg,hr⟩ := h
  obtain ⟨G,hG⟩ := M.grow g z w
  have incl : ∀ u v, M.Link g u v → M.Link G u v := fun u v hl => (hG u v).mpr (.inl hl)
  refine ⟨G,(hG _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro i j hl
  rcases (hG i j).mp hl with old | ⟨rfl,rfl⟩
  · exact (hr _ _ old).mono incl
  exact ⟨hz,hw,.inr ⟨x,y,hn,incl _ _ hg,hs⟩⟩

theorem Hist.zero (h : M.Hist A R x y) (hx : M.Zero x) : A y := by
  rcases h.unroll with hz | ⟨p,_,hn,_⟩
  · exact hz.2
  exact (hn.not_zero hx).elim

theorem Hist.pred (h : M.Hist A R z w) (hn : M.Next x z) :
    ∃ y, M.Hist A R x y ∧ R y w := by
  rcases h.unroll with hz | ⟨p,q,hp,hq,hr⟩
  · exact (hn.not_zero hz.1).elim
  have he := h.dom.1.pred_unique hn hp
  subst p; exact ⟨q,hq,hr⟩

/-- Uniform iteration with no choice of a graph of witnesses outside the model. -/
theorem Hist.total (hd : Def2 M (M.Hist A R)) (hx : M.Dom x)
    (initial : ∃ y, M.Dom y ∧ A y)
    (step : ∀ y, M.Dom y → ∃ w, M.Dom w ∧ R y w) : ∃ y, M.Hist A R x y := by
  refine hx.induct (P := fun u => ∃ y, M.Hist A R u y) ?_ ?_ ?_
  · intro n t ht; apply DF.ex; exact hd ht.up .top
  · intro u hu; obtain ⟨y,hy,ha⟩ := initial; exact ⟨y,start hu hy ha⟩
  intro u v _ hn h
  obtain ⟨y,hy⟩ := h
  obtain ⟨w,hw,hr⟩ := step _ hy.dom.2
  exact ⟨w,hy.append hn hw hr⟩

#print axioms df_times
#print axioms Hist.total
#print axioms Hist.pred
end ConjectureMachines.Zf173.Logic.PAInterp.Space
