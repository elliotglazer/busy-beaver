module

public import PAOrders

/-! Ordered records without extensionality. Decode the first component by intersection
    and the unordered pair of components by union. Neither operation must exist as a set. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Space

variable (M : Space)

def Code (q x y : M.U) :=
  (∀ u, (∀ s, M.mem s q → M.mem u s) ↔ u = x) ∧
  (∀ u, (∃ s, M.mem s q ∧ M.mem u s) ↔ u = x ∨ u = y)

def Link (g x y : M.U) := ∃ q, M.mem q g ∧ M.Code q x y

theorem df_code : Def3 M M.Code := by
  intro n q x y hq hx hy
  unfold Code; apply DF.and
  · apply DF.all; refine DF.iff ?_ (DF.eq .top hx.up)
    apply DF.all; exact (DF.mem .top hq.up.up).imp (DF.mem Term.top.up .top)
  · apply DF.all; refine DF.iff ?_ ((DF.eq .top hx.up).or (DF.eq .top hy.up))
    apply DF.ex; exact (DF.mem .top hq.up.up).and (DF.mem Term.top.up .top)

theorem df_link : Def3 M M.Link := by
  intro n g x y hg hx hy
  unfold Link; apply DF.ex; exact (DF.mem .top hg.up).and (M.df_code .top hx.up hy.up)

theorem singleton (x : M.U) : ∃ s, ∀ u, M.mem u s ↔ u = x := by
  obtain ⟨e,he⟩ := M.empty
  obtain ⟨s,hs⟩ := M.adjoin e x
  exact ⟨s,fun u => ⟨fun h => ((hs u).mp h).resolve_left (he u),fun h => (hs u).mpr (.inr h)⟩⟩

theorem doubleton (x y : M.U) : ∃ t, ∀ u, M.mem u t ↔ u = x ∨ u = y := by
  obtain ⟨s,hs⟩ := M.singleton x
  obtain ⟨t,ht⟩ := M.adjoin s y
  exact ⟨t,fun u => (ht u).trans (or_congr (hs _) Iff.rfl)⟩

theorem record (x y : M.U) : ∃ q, M.Code q x y := by
  obtain ⟨s,hs⟩ := M.singleton x
  obtain ⟨t,ht⟩ := M.doubleton x y
  obtain ⟨q,hq⟩ := M.doubleton s t
  refine ⟨q,fun u => ⟨fun h => (hs u).mp (h s ((hq s).mpr (.inl rfl))),?_⟩,fun u => ⟨?_,?_⟩⟩
  · rintro rfl a ha
    rcases (hq a).mp ha with rfl | rfl
    · exact (hs _).mpr rfl
    exact (ht _).mpr (.inl rfl)
  · rintro ⟨a,ha,hu⟩
    rcases (hq a).mp ha with rfl | rfl
    · exact .inl ((hs _).mp hu)
    exact (ht _).mp hu
  · intro h; exact ⟨t,(hq _).mpr (.inr rfl),(ht _).mpr h⟩

theorem Code.unique {M : Space} {q x y u v : M.U} (h : M.Code q x y) (k : M.Code q u v) :
    x = u ∧ y = v := by
  have e := (k.1 x).mp ((h.1 x).mpr rfl)
  subst u; refine ⟨rfl,?_⟩
  have hy := (k.2 y).mp ((h.2 y).mpr (.inr rfl))
  have hv := (h.2 v).mp ((k.2 v).mpr (.inr rfl))
  rcases hy with hy | hy
  · rcases hv with hv | hv
    · exact hy.trans hv.symm
    exact hv.symm
  exact hy

theorem grow (g x y : M.U) : ∃ G, ∀ u v, M.Link G u v ↔ M.Link g u v ∨ (u = x ∧ v = y) := by
  obtain ⟨q,hq⟩ := M.record x y
  obtain ⟨G,hG⟩ := M.adjoin g q
  refine ⟨G,fun u v => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,h⟩
    rcases (hG p).mp hp with hp | hp
    · exact .inl ⟨p,hp,h⟩
    subst p; exact .inr (h.unique hq)
  · rintro (⟨p,hp,h⟩ | ⟨rfl,rfl⟩)
    · exact ⟨p,(hG p).mpr (.inl hp),h⟩
    exact ⟨q,(hG q).mpr (.inr rfl),hq⟩

#print axioms grow
end ConjectureMachines.Zf173.Logic.PAInterp.Space
