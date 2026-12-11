import Universe

namespace Quine.Shift
noncomputable section
variable {V : Type} {N : NF V} (q : Shift N) {γ : Types} {i : Nat}

-- General lambda formation at each admissible type.
def lam (i : Nat) (f : V → V) (d : Rel N.mem (i+8) (fun x y => f x = y)) :=
  Classical.choose (q.realize i (fun x y => f x = y) d (fun _ => ⟨_,rfl⟩)
    (fun _ _ _ a b => a.symm.trans b))
theorem lamSpec (i : Nat) (f : V → V) (d : Rel N.mem (i+8) (fun x y => f x = y))
    (x : V) : q.ap (q.lam i f d) x = f x :=
  (Classical.choose_spec (q.realize i (fun x y => f x = y) d (fun _ => ⟨_,rfl⟩)
    (fun _ _ _ a b => a.symm.trans b)) x).symm
theorem pointwise {u v : V} {f : V → V} (p : ∀ z, q.ap u z = f z) :
    (∀ x y, q.ap v x = y ↔ f x = y) ↔ u=v :=
  ⟨fun h => q.apExt u v fun x => (p x).trans ((h x _).mp rfl),
   fun e x y => by rw [←e,p]⟩

def k (x : V) := q.lam 0 (fun _ => x) (fun _ y => D.eq (par x) y)
theorem ka (x y : V) : q.ap (q.k x) y = x := q.lamSpec 0 (fun _ => x) (fun _ t => D.eq (par x) t) y
theorem kD (x : T V γ (i+8)) (b : T V γ (i+9)) :
    D N.mem γ (fun e => q.k (x e) = b e) :=
  (D.all (i+8) (q.apD b.up top x.up)).congr fun e =>
    ⟨fun h => q.apExt _ _ fun y => (q.ka (x e) y).trans (h y).symm,
     fun h y => by change q.ap (b e) y = x e; rw [←h,q.ka]⟩

def rhs (c b x : V) := q.ap (q.ap c (q.k x)) (q.ap b x)
theorem rhsD (c : T V γ (i+10)) (b : T V γ (i+9)) (x y : T V γ (i+8)) :
    D N.mem γ (fun e => q.rhs (c e) (b e) (x e) = y e) :=
  (D.ex (i+9) ((q.kD x.up top).and
    (D.ex (i+9) ((q.apD c.up.up top.up top).and
      (D.ex (i+8) ((q.apD b.up.up.up x.up.up.up top).and
        (q.apD (i:=i) top.up top y.up.up.up))))))).congr fun e => by
    change (∃ k, q.k (x e) = k ∧ ∃ u, q.ap (c e) k = u ∧
      ∃ v, q.ap (b e) (x e) = v ∧ q.ap u v = y e) ↔ _
    simp [rhs]
def inner (c b : V) := q.lam 0 (q.rhs c b)
  (fun x y => q.rhsD (i:=0) (par c) (par b) x y)
theorem innerSpec (c b x : V) : q.ap (q.inner c b) x = q.rhs c b x :=
  q.lamSpec 0 (q.rhs c b) (fun w t => q.rhsD (i:=0) (par c) (par b) w t) x
theorem innerD (c : T V γ (i+10)) (b t : T V γ (i+9)) :
    D N.mem γ (fun e => q.inner (c e) (b e) = t e) :=
  (D.all (i+8) (D.all (i+8) ((q.apD t.up.up top.up top).iff
      (q.rhsD c.up.up b.up.up top.up top)))).congr
    fun e => q.pointwise (v:=t e) (q.innerSpec (c e) (b e))
def middle (c : V) := q.lam 1 (q.inner c) (fun b t => q.innerD (i:=0) (par c) b t)
theorem middleSpec (c b : V) : q.ap (q.middle c) b = q.inner c b :=
  q.lamSpec 1 (q.inner c) (fun w t => q.innerD (i:=0) (par c) w t) b
theorem middleD (c t : T V γ (i+10)) :
    D N.mem γ (fun e => q.middle (c e) = t e) :=
  (D.all (i+9) (D.all (i+9) ((q.apD t.up.up top.up top).iff
      (q.innerD c.up.up top.up top)))).congr fun e => q.pointwise (v:=t e) (q.middleSpec (c e))
def abstractor := q.lam 2 q.middle (fun c t => q.middleD (i:=0) c t)
theorem sa (c b x : V) :
    q.ap (q.ap (q.ap q.abstractor c) b) x = q.ap (q.ap c (q.k x)) (q.ap b x) := by
  unfold abstractor
  rw [q.lamSpec 2 q.middle (fun u t => q.middleD (i:=0) u t),q.middleSpec,q.innerSpec]
  rfl
#print axioms Quine.Shift.sa
end
end Quine.Shift
