-- Adapted for the joint 147-state calculus, December 2026.
module
public import Box
/-! Relative worlds, activation and independent controlling coordinates. -/
@[expose] public section
namespace ConjectureMachines.Zf173.Logic.Vault
open CGB2Proof
def bot := cQ 0 1
def Live (w : World) := ¬w.val bot
def Admits (k : Nat) := ∀ {w v}, Live w → Rel k w v → Live v
def Good (x : Nat) := ∀ w, Live w → w.val x
def Stable (i x : Nat) := ∀ {w v}, Live w → Rel i w v → w.val x → v.val x

theorem activate {k x : Nat} (hk : ∀ w : World, w.val bot → w.val k)
    (h : Good x) {w : World} (nk : ¬ w.val k) : w.val (cQ k x) := by
  have j : CGB2Proof (either (cQ 0 k) x) := by
    apply via; intro v; rw [v.disj]
    by_cases f : v.val bot
    · exact Or.inl ((v.box _ _).mpr fun y r => hk y (r (four v f)))
    · exact Or.inr (h v f)
  have l := (law w nk (w.ax (gen 0 (gen k j)))).1
  exact w.arrow.mp (w.ax (mono k (via fun y => y.arrow.mpr (proj y)))) (proj w l)

def ord (n : Nat) := cI (cQ n 0) bot
theorem atOrd (w : World) (n : Nat) : w.val (ord n) ↔ w.val bot := by
  rw [ord,w.arrow]
  exact ⟨fun f => f (w.ax (gen n ax0)),fun f _ => f⟩

theorem inactive {w : World} (h : Live w) (n : Nat) : ¬w.val (ord n) :=
  fun p => h ((atOrd w n).mp p)
theorem ordinary (n : Nat) : Admits (ord n) := by
  intro w v hw r fv
  obtain ⟨x,no⟩ := v.gap
  have g : Good (cI bot x) := fun y f => y.arrow.mpr fun b => (f b).elim
  exact no (v.arrow.mp (r (activate (k:=ord n) (fun u => (atOrd u n).mpr) g (inactive hw n))) fv)

theorem guarded {a d h : Nat} {w : World} (ad : a ≠ d) (ah : a ≠ h)
    (off : ¬ w.val a) : w.val (cVMQ a d h) ∧ ¬w.val (cCoreQ a d h) := by
  have g := w.ax (axG _ _ _ ad ah)
  rw [cAxG,w.arrow,w.arrow] at g
  exact ⟨Classical.byContradiction fun no => off (g fun x => (no x).elim),
    fun x => off (g fun _ => x)⟩

theorem witness {a d h : Nat} {w : World} (ad : a ≠ d) (ah : a ≠ h)
    (off : ¬ w.val a) :
    ∃ v, Rel a w v ∧ v.val (cQ h (cMat a d h)) ∧
        v.val (cI (cN a h) (cQ a d)) ∧ ¬v.val a := by
  have g := (guarded ad ah off).2
  rw [cCoreQ,w.box] at g
  apply Classical.byContradiction
  intro no; apply g; intro v r
  rw [v.arrow,v.arrow]
  exact fun p l => Classical.byContradiction fun x => no ⟨v,r,p,l,x⟩

/-- At a row where the output fails, the gate matrix forces absence and
    the source formula whenever its left premise holds. -/
theorem rowForces {a d h : Nat} {w : World} (off : ¬ w.val a)
    (mat : w.val (cMat a d h))
    (ante : (w.val (cN a h) → w.val (cN d h)) → w.val (cQ a d)) :
    w.val (cN a h) ∧ w.val d := by
  simp only [cMat,w.arrow] at mat
  exact ⟨Classical.byContradiction fun nx =>
      off (mat ante fun x => (nx x).elim),
    Classical.byContradiction fun nd =>
      off (mat ante fun _ y => (nd y).elim)⟩

theorem injPair {a b x y : Nat} (e : cPair a b = cPair x y) : a=x ∧ b=y := by
  have p := congrArg cUnpair e
  rwa [cUnpair_cPair,cUnpair_cPair,Prod.mk.injEq] at p
theorem injI {a b x y : Nat} (e : cI a b = cI x y) : a=x ∧ b=y :=
  injPair (by unfold cI at e; omega)
theorem injOrd {a b : Nat} (e : ord a = ord b) : a=b := by
  have u := (injI e).1
  unfold cQ at u
  exact (injPair (a:=0) (x:=0) (b:=a) (y:=b) (by omega)).2
def ctrl (n : Nat) := ord (n+1)
def flag (n : Nat) := cN (ctrl n) (ord 0)
theorem ctrl_ne (n : Nat) : ctrl n ≠ ord 0 := fun e => Nat.succ_ne_zero _ (injOrd e)
theorem ctrl_inj {n m : Nat} (e : ctrl n = ctrl m) : n=m := Nat.succ.inj (injOrd e)

theorem onFlag (i : Nat) {w : World} (hw : Live w) :
    ∃ v, Rel (ctrl i) w v ∧ v.val (flag i) := by
  have ne : ctrl i ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 4) (four_le_cI _ _))
  obtain ⟨v,r,p,_,nv⟩ := witness ne (ctrl_ne i) (inactive hw _)
  exact ⟨v,r,(rowForces nv (proj v p) (fun _ => v.ax (gen _ ax0))).1⟩
theorem offFlag (i : Nat) {w : World} (hw : Live w) :
    ∃ v, Rel (ctrl i) w v ∧ ¬v.val (flag i) := by
  obtain ⟨v,r,_,p,_⟩ := witness (ctrl_ne i) (ctrl_ne i) (inactive hw _)
  exact ⟨v,r,fun x => inactive (ordinary _ hw r) 0 (proj v (v.arrow.mp p x))⟩

def key (i b : Nat) := cI (cI (cI (flag i) bot) (cI b bot)) bot
theorem keyOff {w : World} {i : Nat} (hw : Live w) (on : w.val (flag i)) (b : Nat) :
    ¬w.val (key i b) := by
  rw [key,w.arrow,w.arrow,w.arrow]
  exact fun f => hw (f fun p => (hw (p on)).elim)
theorem keyVal {w : World} {i : Nat} (hw : Live w) (off : ¬w.val (flag i)) (b : Nat) :
    w.val (key i b) ↔ w.val b := by
  rw [key,w.arrow,w.arrow,w.arrow,w.arrow]
  exact ⟨fun f => Classical.byContradiction fun h =>
    hw (f fun _ x => (h x).elim),fun x f => f (fun y => (off y).elim) x⟩

theorem admKey (i b : Nat) : Admits (key i b) := by
  intro w v hw r hv
  obtain ⟨x,no⟩ := v.gap
  obtain ⟨u,s,on⟩ := onFlag i hw
  have g : Good (cQ (ctrl i) (cI bot x)) := by
    intro y hy
    rw [y.box]
    exact fun z yz => z.arrow.mpr fun h => (ordinary _ hy yz h).elim
  have a := activate (k:=key i b) (fun y h => y.arrow.mpr fun _ => h)
    g (keyOff (ordinary _ hw s) on b)
  exact no (v.arrow.mp (r (s.rev (interchange u (inactive (ordinary _ hw s) _) a))) hv)

theorem keyNe (i b j : Nat) : key i b ≠ ord j := by
  intro e
  have h := (injI e).1
  unfold cI cQ at h; omega
theorem keyInj {i b j c : Nat} (e : key i b = key j c) : i=j := by
  have h := (injI (injI (injI e).1).1).1
  unfold flag cN cM at h
  exact ctrl_inj (injPair (a:=ctrl i) (x:=ctrl j) (b:=ord 0) (y:=ord 0) (by omega)).1

theorem stableImp {t x y : Nat} (ht : Admits t) (hx : Stable t x) (hy : Stable t y) :
    Stable t (cI x y) := by
  intro w v hw r f
  exact v.arrow.mpr fun p => hy hw r (w.arrow.mp f (hx (ht hw r) r.rev p))

theorem stableAtom {n a d : Nat} (e : ord n ≠ a) (f : ord n ≠ d) :
    Stable (ord n) (cN a d) := by
  intro w v hw r x
  exact r (w.arrow.mp (guarded e f (inactive hw _)).1 x)

theorem stableBox {n k x : Nat} (hk : Admits k) (hx : Stable (ord n) x) :
    Stable (ord n) (cQ k x) := by
  intro w v hw r q
  apply r
  apply interchange w (inactive hw n)
  rw [w.box]
  intro y s
  exact (y.box _ _).mpr fun _ z => hx (hk hw s) z (s q)
#print axioms admKey
end ConjectureMachines.Zf173.Logic.Vault
