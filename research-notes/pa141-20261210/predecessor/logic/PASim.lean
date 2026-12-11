module

public import PAHist

/-! Synchronized iteration gives arithmetic equality, addition and multiplication.
    All inductions compare histories through definable relations in the original language. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Space

variable {M : Space} {a b x y z w u v : M.U}

theorem Sim.dom (h : M.Sim x y) : M.Dom x ∧ M.Dom y := Hist.dom h
theorem Sim.zero (hx : M.Zero x) (hy : M.Zero y) : M.Sim x y := Hist.start hx hy.dom hy
theorem Sim.zero_right (h : M.Sim x y) (hx : M.Zero x) : M.Zero y := Hist.zero h hx
theorem Sim.step (h : M.Sim x y) (hx : M.Next x z) (hy : M.Next y w) : M.Sim z w :=
  Hist.append h hx (h.dom.2.next hy) hy

theorem Sim.back (h : M.Sim z w) (hx : M.Next x z) (hy : M.Next y w) : M.Sim x y := by
  obtain ⟨q,hq,hn⟩ := Hist.pred h hx
  have he := h.dom.2.pred_unique hn hy
  subst q; exact hq

theorem Dom.sim (h : M.Dom x) : M.Sim x x :=
  h.induct (P := fun u => M.Sim u u) (fun hu => M.df_sim hu hu)
    (fun _ hz => Sim.zero hz hz) (fun _ _ _ hn ih => ih.step hn hn)

variable {A B : M.U → Prop} {R S : M.U → M.U → Prop}

/-- Simultaneously compare two arbitrary iterations, allowing different parameters.
    Their graphs, not a metatheoretic relation on assignments, must be definable. -/
theorem Hist.compare (hd : Def2 M (M.Hist A R)) (he : Def2 M (M.Hist B S))
    (base : ∀ p q, A p → B q → M.Sim p q)
    (step : ∀ p q r s, M.Sim p q → R p r → S q s → M.Sim r s)
    (h : M.Sim x u) (d : M.Hist A R x y) (e : M.Hist B S u v) : M.Sim y v := by
  let P (i : M.U) := ∀ j r s, M.Sim i j → M.Hist A R i r → M.Hist B S j s → M.Sim r s
  have hp : Def1 M P := by
    intro n i hi; unfold P
    apply DF.all; apply DF.all; apply DF.all
    exact (M.df_sim hi.up.up.up Term.top.up.up).imp
      ((hd hi.up.up.up Term.top.up).imp ((he Term.top.up.up .top).imp (M.df_sim Term.top.up .top)))
  refine h.dom.1.induct hp ?_ ?_ u y v h d e
  · intro i hi j r s hij hir hjs
    exact base r s (hir.zero hi) (hjs.zero (hij.zero_right hi))
  intro i i' _ hn ih j r s hij hir hjs
  obtain ⟨j₀,h₀,hj⟩ := Hist.pred hij hn
  obtain ⟨r₀,hr₀,hr⟩ := hir.pred hn
  obtain ⟨s₀,hs₀,hs⟩ := hjs.pred hj
  exact step _ _ _ _ (ih _ _ _ h₀ hr₀ hs₀) hr hs

theorem Sim.fork (h : M.Sim x y) (k : M.Sim x z) : M.Sim y z :=
  Hist.compare M.df_sim M.df_sim (fun _ _ hp hq => Sim.zero hp hq)
    (fun _ _ _ _ hp hn hm => hp.step hn hm) h.dom.1.sim h k

theorem Sim.symm (h : M.Sim x y) : M.Sim y x := h.fork h.dom.1.sim

theorem Sim.trans (h : M.Sim x y) (k : M.Sim y z) : M.Sim x z := h.symm.fork k

theorem Plus.dom (h : M.Plus a x y) : M.Dom x ∧ M.Dom y := Hist.dom h
theorem Times.dom (h : M.Times a x y) : M.Dom x ∧ M.Dom y := Hist.dom h

theorem Plus.total (ha : M.Dom a) (hx : M.Dom x) : ∃ y, M.Plus a x y := by
  have hd : Def2 M (M.Plus a) := fun hu hv => M.df_plus (.const a) hu hv
  refine Hist.total hd hx ⟨a,ha,ha.sim⟩ ?_
  intro v hv; obtain ⟨w,hw⟩ := M.next_exists v
  exact ⟨w,hv.next hw,hw⟩

theorem Times.total (ha : M.Dom a) (hx : M.Dom x) : ∃ y, M.Times a x y := by
  have hd : Def2 M (M.Times a) := fun hu hv => M.df_times (.const a) hu hv
  obtain ⟨e,he⟩ := M.zero_exists
  refine Hist.total hd hx ⟨e,he.dom,he⟩ ?_
  intro v hv; obtain ⟨w,hw⟩ := Plus.total hv ha
  exact ⟨w,hw.dom.2,hw⟩

theorem Plus.compare (ha : M.Sim a b) (hx : M.Sim x u) (d : M.Plus a x y) (e : M.Plus b u v) :
    M.Sim y v := by
  have hd : Def2 M (M.Plus a) := fun hu hv => M.df_plus (.const a) hu hv
  have he : Def2 M (M.Plus b) := fun hu hv => M.df_plus (.const b) hu hv
  exact Hist.compare hd he (fun _ _ hp hq => hp.symm.trans (ha.trans hq))
    (fun _ _ _ _ hp hn hm => hp.step hn hm) hx d e

theorem Times.compare (ha : M.Sim a b) (hx : M.Sim x u) (d : M.Times a x y) (e : M.Times b u v) :
    M.Sim y v := by
  have hd : Def2 M (M.Times a) := fun hu hv => M.df_times (.const a) hu hv
  have he : Def2 M (M.Times b) := fun hu hv => M.df_times (.const b) hu hv
  exact Hist.compare hd he (fun _ _ hp hq => Sim.zero hp hq)
    (fun _ _ _ _ hp hn hm => Plus.compare hp ha hn hm) hx d e

theorem Plus.zero (h : M.Plus a x y) (hx : M.Zero x) : M.Sim a y := Hist.zero h hx
theorem Times.zero (h : M.Times a x y) (hx : M.Zero x) : M.Zero y := Hist.zero h hx

theorem Plus.step (h : M.Plus a x y) (hn : M.Next x z) (hw : M.Next y w) : M.Plus a z w :=
  Hist.append h hn (h.dom.2.next hw) hw

theorem Times.step (h : M.Times a x y) (hn : M.Next x z) (hw : M.Plus y a w) : M.Times a z w :=
  Hist.append h hn hw.dom.2 hw

#print axioms Sim.trans
#print axioms Sim.back
#print axioms Plus.total
#print axioms Times.total
#print axioms Times.compare
end ConjectureMachines.Zf173.Logic.PAInterp.Space
