module

public import PADef

/-!
# The arithmetic domain

Use hereditary transitivity and a predecessor-or-empty condition, together with
minimal elements for every internally represented nonempty subclass. This avoids
assuming global foundation, extensionality or external well-foundedness.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.PAInterp.Space

variable (M : Space)

def Zero (x : M.U) := ∀ u, ¬M.mem u x
def Next (x z : M.U) := ∀ u, M.mem u z ↔ M.mem u x ∨ u = x
def Trans (x : M.U) := ∀ u, M.mem u x → ∀ v, M.mem v u → M.mem v x
def Local (x : M.U) := M.Zero x ∨ ∃ p, M.Next p x
def Good (x : M.U) := M.Trans x ∧ M.Local x
def Minimal (x : M.U) := ∀ b, (∃ u, M.mem u x ∧ M.mem u b) →
  ∃ u, M.mem u x ∧ M.mem u b ∧ ∀ v, M.mem v u → ¬ M.mem v b
def Dom (x : M.U) := M.Good x ∧ (∀ u, M.mem u x → M.Good u) ∧ M.Minimal x

theorem df_zero : Def1 M M.Zero := by
  intro n x hx
  unfold Zero; apply DF.all; exact (DF.mem .top hx.up).neg

theorem df_next : Def2 M M.Next := by
  intro n x z hx hz
  unfold Next; apply DF.all
  exact (DF.mem .top hz.up).iff ((DF.mem .top hx.up).or (DF.eq .top hx.up))

theorem df_trans : Def1 M M.Trans := by
  intro n x hx
  unfold Trans; apply DF.all; apply DF.imp (DF.mem .top hx.up); apply DF.all
  exact (DF.mem .top Term.top.up).imp (DF.mem .top hx.up.up)

theorem df_local : Def1 M M.Local := by
  intro n x hx
  unfold Local; apply DF.or (M.df_zero hx); apply DF.ex; exact M.df_next .top hx.up

theorem df_good : Def1 M M.Good := by
  intro n x hx; exact (M.df_trans hx).and (M.df_local hx)

theorem df_minimal : Def1 M M.Minimal := by
  intro n x hx
  unfold Minimal; apply DF.all; apply DF.imp
  · apply DF.ex; exact (DF.mem .top hx.up.up).and (DF.mem .top Term.top.up)
  apply DF.ex
  apply DF.and (DF.mem .top hx.up.up)
  apply DF.and (DF.mem .top Term.top.up)
  apply DF.all
  exact (DF.mem .top Term.top.up).imp (DF.mem .top Term.top.up.up).neg

theorem df_dom : Def1 M M.Dom := by
  intro n x hx
  unfold Dom; refine (M.df_good hx).and (DF.and ?_ (M.df_minimal hx))
  apply DF.all; exact (DF.mem .top hx.up).imp (M.df_good .top)

theorem zero_exists : ∃ x, M.Zero x := M.empty
theorem next_exists (x : M.U) : ∃ z, M.Next x z := M.adjoin x x

variable {M : Space} {x y z p q : M.U}

theorem Next.last (h : M.Next x z) : M.mem x z := (h x).mpr (.inr rfl)
theorem Next.not_zero (h : M.Next x z) : ¬M.Zero z := fun k => k _ h.last
theorem Next.include (h : M.Next x z) (hmem : M.mem y x) : M.mem y z := (h y).mpr (.inl hmem)

theorem Zero.dom (h : M.Zero x) : M.Dom x := by
  refine ⟨⟨fun u hu => (h u hu).elim,.inl h⟩,fun u hu => (h u hu).elim,?_⟩
  rintro b ⟨u,hu,_⟩; exact (h u hu).elim

theorem Dom.trans (h : M.Dom x) : M.Trans x := h.1.1
theorem Dom.local_cases (h : M.Dom x) : M.Local x := h.1.2
theorem Dom.minimal (h : M.Dom x) : M.Minimal x := h.2.2

theorem Dom.down (h : M.Dom x) (hy : M.mem y x) : M.Dom y := by
  have gy := h.2.1 _ hy
  refine ⟨gy,fun u hu => h.2.1 _ (h.trans y hy u hu),?_⟩
  rintro b ⟨u,hu,hb⟩
  obtain ⟨c,hc⟩ := M.sep y (P := fun v => M.mem v b) (fun ht => DF.mem ht (.const b))
  obtain ⟨a,_,ha,hm⟩ := h.minimal c ⟨u,h.trans _ hy _ hu,(hc u).mpr ⟨hu,hb⟩⟩
  obtain ⟨hay,hab⟩ := (hc a).mp ha
  exact ⟨a,hay,hab,fun v hv hb' => hm v hv ((hc v).mpr ⟨gy.1 _ hay _ hv,hb'⟩)⟩

theorem Dom.irrefl (h : M.Dom x) : ¬M.mem x x := by
  intro hx
  obtain ⟨e,he⟩ := M.empty
  obtain ⟨b,hb⟩ := M.adjoin e x
  have hbx := (hb x).mpr (.inr rfl)
  obtain ⟨a,_,ha,hm⟩ := h.minimal b ⟨x,hx,hbx⟩
  have hax := ((hb a).mp ha).resolve_left (he a)
  subst a; exact hm _ hx hbx

theorem Dom.next (h : M.Dom x) (k : M.Next x z) : M.Dom z := by
  refine ⟨⟨?_,.inr ⟨x,k⟩⟩,?_,?_⟩
  · intro u hu v hv
    rcases (k u).mp hu with hu | rfl
    · exact k.include (h.trans u hu v hv)
    exact k.include hv
  · intro u hu
    rcases (k u).mp hu with hu | rfl
    · exact h.2.1 _ hu
    exact h.1
  · rintro b ⟨u,hu,hb⟩
    by_cases hold : ∃ a, M.mem a x ∧ M.mem a b
    · obtain ⟨a,ha,hba,hm⟩ := h.minimal _ hold
      exact ⟨a,k.include ha,hba,hm⟩
    have e := ((k u).mp hu).resolve_left (fun hm => hold ⟨u,hm,hb⟩)
    subst u; exact ⟨x,k.last,hb,fun v hv hvb => hold ⟨v,hv,hvb⟩⟩

theorem Dom.pred_unique (h : M.Dom z) (h₁ : M.Next x z) (h₂ : M.Next y z) : x = y := by
  by_cases e : x = y
  · exact e
  have hxy := ((h₂ x).mp h₁.last).resolve_right e
  have hyx := ((h₁ y).mp h₂.last).resolve_right (fun k => e k.symm)
  have hx := h.down h₁.last
  exact (hx.irrefl (hx.trans _ hyx _ hxy)).elim

/-- Induction over every uniformly first-order definable predicate with parameters.
    The least failure is sought in a separated subset of the argument, never in an
    arbitrary external collection of objects. -/
theorem Dom.induct {P : M.U → Prop} (h : M.Dom x) (hp : Def1 M P)
    (base : ∀ a, M.Zero a → P a)
    (step : ∀ a b, M.Dom a → M.Next a b → P a → P b) : P x := by
  have progress : ∀ a, M.Dom a → (∀ p, M.mem p a → P p) → P a := by
    intro a ha ht
    rcases ha.local_cases with hz | ⟨p,hp'⟩
    · exact base a hz
    exact step p a (ha.down hp'.last) hp' (ht p hp'.last)
  apply progress _ h
  intro u hu
  apply Classical.byContradiction; intro bad
  obtain ⟨b,hb⟩ := M.sep x (P := fun v => ¬P v) (fun ht => (hp ht).neg)
  obtain ⟨a,ha,hab,hm⟩ := h.minimal b ⟨u,hu,(hb u).mpr ⟨hu,bad⟩⟩
  apply ((hb a).mp hab).2
  refine progress a (h.down ha) (fun p hp' => Classical.byContradiction (fun hn => ?_))
  exact hm _ hp' ((hb p).mpr ⟨h.trans _ ha _ hp',hn⟩)

#print axioms df_dom
#print axioms Dom.induct
#print axioms Dom.pred_unique
end ConjectureMachines.Zf173.Logic.PAInterp.Space
