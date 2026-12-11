import ZSetSets
open OrdinaryReview ConjectureMachines.Zf173.Logic ConjectureMachines.Semantics.Zf173
namespace Hier
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {M : Str} {a x y : M.D}

theorem W.down (w : W M x) (h : M.E y x) : W M y := by
  obtain ⟨d,t,r,e⟩ := w
  exact ⟨d,t,r,t _ e _ h⟩

theorem W.min (w : W M a) (ne : ∃ x, M.E x a) :
    ∃ x, M.E x a ∧ ∀ z, M.E z x → ¬M.E z a := by
  obtain ⟨d,t,r,e⟩ := w
  exact r _ (t _ e) ne

theorem Basic.leastUnique (b : Basic M) {l k} (h : Least M x l) (g : Least M x k) : l=k :=
  b.ext _ _ (fun z => ⟨h.2.2 k g.1 g.2.1 z,g.2.2 l h.1 h.2.1 z⟩)

/-- Intersect all transitive containers within a single given one. -/
theorem Basic.least (b : Basic M) (w : W M x) : ∃ l, Least M x l ∧ Reg M l := by
  obtain ⟨d,t,r,e⟩ := w
  let P := fun z => ∀ q, M.E x q → Trans M q → M.E z q
  have f : Form (base M 2) (fun g => ∀ q, M.E (g 1) q → Trans M q → M.E (g 0) q) := by
    basicDef b.em
  have u : Un M P := f.un (fun _ => x)
  obtain ⟨l,hl⟩ := b.sep d P u
  have sub : Sub M l d := fun z hz => ((hl z).mp hz).1
  refine ⟨l,⟨(hl x).mpr ⟨e,fun _ h _ => h⟩,?_,?_⟩,?_⟩
  · intro y hy z hz
    have p := ((hl y).mp hy).2
    exact (hl z).mpr ⟨t y (sub y hy) z hz,fun q h k => k y (p q h k) z hz⟩
  · exact fun q h k z hz => ((hl z).mp hz).2 q h k
  · exact fun q h => r q (fun z hz => sub z (h z hz))

/-- One point of intersection with a regular transitive set gives a minimal
    point of the entire test set. -/
theorem Basic.localMin (b : Basic M) {d q} (t : Trans M d) (r : Reg M d)
    (e : M.E x q) (h : M.E x d) : ∃ y, M.E y q ∧ ∀ z, M.E z y → ¬M.E z q := by
  have u : Un M (fun z => M.E z d) := ⟨.mem 0 1,fun _ => d,fun _ => Iff.rfl⟩
  obtain ⟨a,ha⟩ := b.sep q _ u
  obtain ⟨y,hy,hm⟩ := r a (fun z hz => ((ha z).mp hz).2) ⟨x,(ha x).mpr ⟨e,h⟩⟩
  have p := (ha y).mp hy
  exact ⟨y,p.1,fun z hz k => hm z hz ((ha z).mpr ⟨k,t y p.2 z hz⟩)⟩

/-- A set of W-elements belongs to W, with no appeal to ordinal recursion. -/
theorem Basic.closed (b : Basic M) (h : ∀ x, M.E x a → W M x) : W M a := by
  have f : Form (base M 2) (fun g => Least M (g 0) (g 1)) := by
    apply Form.least b.em <;> termDef
  have rel : Bin M (Least M) := f.bin (fun _ => M.d)
  obtain ⟨l,hl⟩ := b.image a _ rel (fun _ _ _ _ => b.leastUnique)
  have regular (k) (hk : M.E k l) : Trans M k ∧ Reg M k := by
    obtain ⟨x,hx,hk⟩ := (hl k).mp hk
    obtain ⟨u,hu,r⟩ := b.least (h _ hx)
    exact ⟨hk.2.1,(b.leastUnique hu hk) ▸ r⟩
  obtain ⟨d,hd⟩ := b.uni l
  have sub : Sub M a d := by
    intro x hx
    obtain ⟨k,hk,_⟩ := b.least (h _ hx)
    exact (hd x).mpr ⟨k,hk.1,(hl k).mpr ⟨x,hx,hk⟩⟩
  have t : Trans M d := by
    intro x hx z hz
    obtain ⟨k,ex,ek⟩ := (hd x).mp hx
    exact (hd z).mpr ⟨k,(regular k ek).1 x ex z hz,ek⟩
  obtain ⟨p,hp⟩ := b.add d a
  refine ⟨p,?_,?_,(hp a).mpr (.inr rfl)⟩
  · intro x hx z hz
    apply (hp z).mpr
    apply Or.inl
    rcases (hp x).mp hx with e|rfl
    · exact t _ e _ hz
    · exact sub _ hz
  · rintro q hq ⟨x,hx⟩
    cases b.em (∃ z, M.E z q ∧ M.E z d) with
    | inl meet =>
      obtain ⟨z,ez,kz⟩ := meet
      obtain ⟨k,e,k'⟩ := (hd z).mp kz
      exact b.localMin (regular k k').1 (regular k k').2 ez e
    | inr disjoint =>
      have e : x=a := ((hp x).mp (hq _ hx)).resolve_left (fun k => disjoint ⟨x,hx,k⟩)
      subst x
      exact ⟨a,hx,fun z hz eq => disjoint ⟨z,eq,sub z hz⟩⟩

theorem Basic.zeroW (b : Basic M) (h : Empty M x) : W M x :=
  b.closed (fun z e => False.elim (h z e))

theorem Basic.addW (b : Basic M) {s} (h : W M x) (k : Add M x x s) : W M s :=
  b.closed (fun z e => ((k z).mp e).elim h.down (fun d => d.symm ▸ h))

#print axioms Basic.closed
end Hier
