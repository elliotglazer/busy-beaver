import Init

/- Private semantic audit of the unboxed transfers and conditional VM.  2026-12-05.
   This proves a local theorem over arbitrary symmetric frames.  No invocation of
   modal completeness, arithmetic internalization, or physical machine code. -/
namespace Chime

inductive Form where
  | raw (n : Nat)
  | bot
  | mem (x y : Nat)
  | eq (x y : Nat)
  | imp (p q : Form)
  | box (i : Nat) (p : Form)
  | dia (i : Nat) (p : Form)
  | both (p q : Form)
  | neg (p : Form)

structure Frame (W : Type) where
  v : Nat → W → Prop
  r : Nat → W → W → Prop
  m : Nat → Nat → W → Prop
  e : Nat → Nat → W → Prop

variable {W : Type}

def ev (f : Frame W) : Form → W → Prop
  | .raw n, w => f.v n w
  | .bot, _ => False
  | .mem x y, w => f.m x y w
  | .eq x y, w => f.e x y w
  | .imp p q, w => ev f p w → ev f q w
  | .box i p, w => ∀ v, f.r i w v → ev f p v
  | .dia i p, w => ∃ v, f.r i w v ∧ ev f p v
  | .both p q, w => ev f p w ∧ ev f q w
  | .neg p, w => ¬ev f p w

def stable (f : Frame W) (z : Nat) (p : Form) : Prop :=
  ∀ {w v}, f.r z w v → ev f p w → ev f p v

def rel (f : Frame W) (b : Bool) (x u : Nat) := if b then f.m x u else f.m u x


/-- B uses positive membership and the negative of the active predicate. -/
def B (f : Frame W) (x c : Nat) (p : W → Prop) (w : W) :=
  ∀ t, f.r x w t → p t → ∃ u, f.r x t u ∧ p u ∧ f.m x c u

def U (f : Frame W) (x y c : Nat) (w : W) :=
  ∀ t, f.r c w t → f.m c y t → f.m c x t

def P (f : Frame W) (x y c : Nat) (p : W → Prop) (w : W) :=
  ∀ t, f.r x w t → f.m x c t → ∃ u, f.r y t u ∧ p u ∧
      ∀ s, f.r y u s → U f x y c s → B f x c p s

structure Laws (f : Frame W) where
  form : Nat → Form
  dne : ∀ (p : Form) (w : W), (¬¬ev f p w) → ev f p w
  sym : ∀ {i w v}, f.r i w v → f.r i v w
  cp : ∀ x y {j k w}, f.m j k w → ∃ v, f.r y w v ∧ f.e x y v
  diagonal : ∀ i w, ¬f.m i i w
  move : ∀ {x y i w v}, i ≠ x → i ≠ y → f.r i w v →
     ev f (form i) w → f.m x y w → ev f (form i) v ∧ f.m x y v
  outgoing : ∀ {x y u w}, u ≠ x → u ≠ y → f.e x y w → f.m x u w → f.m y u w
  incoming : ∀ {x y u w}, u ≠ x → u ≠ y → f.e x y w → f.m u x w → f.m u y w
  rich : ∀ (p : Form) (k : Nat), ∃ c, k < c ∧ ∀ w, ev f (form c) w ↔ ev f p w
  raw : ∀ c x d, c ≠ x → c ≠ d → ∀ w, ∃ v, f.r c w v ∧
      ∃ t, f.r x v t ∧ B f x c (ev f (.neg (form c))) t ∧ P f x d c (ev f (.neg (form c))) t ∧ f.e d x t

variable {f : Frame W}

def Good (l : Laws f) (i : Nat) := ∀ w, ev f (l.form i) w

theorem many (l : Laws f) (k : Nat) : ∃ c, k < c ∧ Good l c := by
  obtain ⟨c,h,e⟩ := l.rich (.neg .bot) k
  exact ⟨c,h,fun w => (e w).mpr (fun h => h)⟩

theorem active (l : Laws f) {i x y w v} (ix : i ≠ x) (iy : i ≠ y) (r : f.r i w v)
    (h : ev f (l.form i) w) (m : f.m x y w) : ev f (l.form i) v ∧ f.m x y v :=
  l.move ix iy r h m

theorem copy (l : Laws f) (x y : Nat) {j k w} (_m : f.m j k w) :
    ∃ v, f.r y w v ∧ f.e x y v := l.cp x y _m

theorem localVM (l : Laws f) {i x y w v} (ix : i ≠ x) (iy : i ≠ y) (r : f.r i w v)
    (h : ev f (l.form i) w) (k : ev f (l.form i) v) : f.m x y w ↔ f.m x y v :=
  ⟨fun a => (active l ix iy r h a).2, fun a => (active l ix iy (l.sym r) k a).2⟩

theorem fw (l : Laws f) (b : Bool) {x y u w} (ux : u ≠ x) (uy : u ≠ y)
    (e : f.e x y w) : rel f b x u w → rel f b y u w := by
  cases b
  · exact l.incoming ux uy e
  · exact l.outgoing ux uy e

theorem vm (l : Laws f) {i x y w v} (g : Good l i) (ix : i ≠ x) (iy : i ≠ y)
    (r : f.r i w v) : f.m x y w ↔ f.m x y v :=
  localVM l ix iy r (g _) (g _)

/-- When a good pair avoids both ends of a mark, both coordinates can
be copied into it.  The pair is fixed before choosing the negative code. -/
def pop (a b : Nat) := Form.dia a (.dia b (.mem a b))

theorem markedPop (l : Laws f) {j k a b w}
    (ga : Good l a) (gb : Good l b) (ab : a ≠ b)
    (aj : a ≠ j) (ak : a ≠ k) (bk : b ≠ k) (m : f.m j k w) :
    ev f (pop a b) w := by
  have jk : k ≠ j := by intro h; subst k; exact l.diagonal _ _ m
  obtain ⟨p,r,e⟩ := copy l j a m
  have mp := l.outgoing jk (Ne.symm ak) e ((vm l ga aj ak r).mp m)
  obtain ⟨q,s,g⟩ := copy l k b mp
  exact ⟨p,r,q,s,l.incoming ak ab g ((vm l gb (Ne.symm ab) bk s).mp mp)⟩

theorem popSelf (l : Laws f) {a b i w v} (ga : Good l a) (gb : Good l b)
    (ab : a ≠ b) (p : ev f (pop a b) w) (r : f.r i w v)
    (iw : ev f (l.form i) w) : ev f (l.form i) v := by
  apply l.dne
  intro iv
  let H := Form.both (l.form i) (.dia i (.neg (l.form i)))
  let L := Form.dia b (.dia a H)
  obtain ⟨u,ru,z,rz,mz⟩ := p
  have lz : ev f L z := ⟨u,l.sym rz,w,l.sym ru,iw,v,r,iv⟩
  obtain ⟨d,hd,ed⟩ := l.rich L (a+b+i)
  obtain ⟨s,hs,es⟩ := l.rich L (a+b+i+d)
  obtain ⟨y,ry,ey⟩ := copy l a d mz
  obtain ⟨dy,my⟩ := active l (by omega) (by omega) ry ((ed z).mpr lz) mz
  have dm := l.outgoing (Ne.symm ab) (by omega) ey my
  obtain ⟨t,rt,et⟩ := copy l b s dm
  obtain ⟨st,mt⟩ := active l (by omega) (by omega) rt ((es y).mpr ((ed y).mp dy)) dm
  have ms := l.incoming (by omega) (by omega) et mt
  obtain ⟨q,rq,o,ro,io,n,rn,no⟩ := (es t).mp st
  have mq := (vm l gb (by omega) (by omega) rq).mp ms
  have mo := (vm l ga (by omega) (by omega) ro).mp mq
  exact no (active l (by omega) (by omega) rn io mo).1

/-- Negative applications of richness use a guarded code, with just two
kinds of marks, j,k and x,c, required to imply the guard. -/
theorem protectedWitness (l : Laws f) {j k x w} (d n : Nat)
    (xj : x ≠ j) (xk : x ≠ k) (g : Form) (gw : ev f g w)
    (mark : ∀ t, ev f g t → ev f (l.form x) t ∧ f.m j k t) :
    ∃ c, n < c ∧ (∀ o, f.m j k o → ¬ev f (l.form c) o → ev f g o) ∧
    ∃ v z s, f.r x v z ∧ f.r x v s ∧ ev f g v ∧ ev f g s ∧ f.m x c s ∧
      P f x d c (ev f (.neg (l.form c))) z ∧ f.e d x z := by
  obtain ⟨a,ha,ga⟩ := many l (x+j+k)
  obtain ⟨b,hb,gb⟩ := many l (a+x+j+k)
  obtain ⟨c,hc,ec⟩ := l.rich (.both (pop a b) (.neg g)) (a+b+x+j+k+d+n)
  have back : ∀ o, ev f (pop a b) o → ¬ev f (l.form c) o → ev f g o :=
    fun o po no => l.dne _ _ (fun ng => no ((ec o).mpr ⟨po,ng⟩))
  have use : ∀ o, f.m j k o → ¬ev f (l.form c) o → ev f g o :=
    fun o m => back o (markedPop l ga gb (by omega) (by omega) (by omega) (by omega) m)
  obtain ⟨v,r,z,rz,bz,pz,ez⟩ := l.raw c x d (by omega) (by omega) w
  have nv : ¬ev f (l.form c) v := by
    intro cv
    have cw := popSelf l ga gb (by omega) ((ec v).mp cv).1 (l.sym r) cv
    exact ((ec w).mp cw).2 gw
  obtain ⟨s,rs,ns,ms⟩ := bz v (l.sym rz) nv
  have gs := back s (markedPop l ga gb (by omega) (by omega) (by omega) (by omega) ms) ns
  obtain ⟨xs,js⟩ := mark s gs
  have mv := (active l xj xk (l.sym rs) xs js).2
  exact ⟨c,by omega,use,v,z,s,rz,rs,use v mv nv,gs,ms,pz,ez⟩

theorem t_raw (l : Laws f) (p : Form) (i : Nat) (w : W) {j k}
    (iw : ev f (l.form i) w) (ij : i ≠ j) (ik : i ≠ k) (m : f.m j k w)
    (pw : ev f p w) : ∃ v, f.r i w v ∧ ev f p v := by
  apply l.dne (.dia i p)
  intro bad
  let g := Form.both (.both p (.box i (.neg p))) (.both (l.form i) (.mem j k))
  have gw : ev f g w := ⟨⟨pw,fun t r pt => bad ⟨t,r,pt⟩⟩,iw,m⟩
  obtain ⟨_,_,_,v,_,s,_,rs,gv,gs,_⟩ := protectedWitness l i i ij ik g gw (fun _ h => h.2)
  exact gv.1.2 s rs gs.1.1

theorem ref_raw (l : Laws f) (p : Form) (i : Nat) (w : W) {j k}
    (iw : ev f (l.form i) w) (ij : i ≠ j) (ik : i ≠ k) (m : f.m j k w)
    (h : ∀ v, f.r i w v → ev f p v) : ev f p w := by
  apply l.dne
  intro nw
  obtain ⟨v,r,nv⟩ := t_raw l (.neg p) i w iw ij ik m nw
  exact nv (h v r)

theorem localRel (l : Laws f) (b : Bool) {x u i w v} (ix : i ≠ x) (iu : i ≠ u)
    (r : f.r i w v) (h : ev f (l.form i) w) (k : ev f (l.form i) v) :
    rel f b x u w ↔ rel f b x u v := by
  cases b
  · exact localVM l iu ix r h k
  · exact localVM l ix iu r h k

def rf (b : Bool) (x u : Nat) : Form := if b then .mem x u else .mem u x

theorem rfe (b : Bool) (x u : Nat) (w : W) : ev f (rf b x u) w ↔ rel f b x u w := by
  cases b <;> exact Iff.rfl

theorem bilateral (l : Laws f) (b : Bool) {x y u w} (ux : u ≠ x) (uy : u ≠ y)
    (e : f.e x y w) {j k} (gx : ev f (l.form x) w)
    (xj : x ≠ j) (xk : x ≠ k) (mw : f.m j k w) : rel f b x u w ↔ rel f b y u w := by
  refine ⟨fw l b ux uy e, ?_⟩
  intro by0
  by_cases xy : x = y
  · exact xy.symm ▸ by0
  refine (rfe b x u w).mp (l.dne (rf b x u) w ?_)
  intro nrf
  have nx : ¬rel f b x u w := fun hh => nrf ((rfe b x u w).mpr hh)
  let g := Form.both (.both (.eq x y) (l.form x))
    (.both (.neg (rf b x u)) (rf b y u))
  have gw : ev f g w := ⟨⟨e,gx⟩,nrf,(rfe b y u w).mpr by0⟩
  obtain ⟨d,hd,ed⟩ := l.rich (.imp (.neg (rf b x u)) g) (x+y+u+j+k)
  have dw := (ed w).mpr (fun _ => gw)
  obtain ⟨p,rp,eyp⟩ := copy l y d mw
  obtain ⟨dp,mp⟩ := active l (by omega) (by omega) rp dw mw
  have np : ¬ev f (rf b x u) p := fun hp =>
    nx ((localRel l b (by omega) (by omega) rp dw dp).mpr ((rfe _ _ _ _).mp hp))
  have gp := (ed p).mp dp np
  have dp0 := fw l b uy (by omega : u ≠ d) eyp ((rfe b y u p).mp gp.2.2)
  let g' := Form.both g (.both (.eq y d) (rf b d u))
  let bad := Form.both g' (.mem j k)
  have gp' : ev f bad p := ⟨⟨gp,eyp,(rfe _ _ _ _).mpr dp0⟩,mp⟩
  obtain ⟨c,hc,ec,v,z,s,rz,rs,gv0,gs0,ms,ps,edx⟩ :=
    protectedWitness l d (x+y+u+d) xj xk bad gp' (fun _ h => ⟨h.1.1.1.2,h.2⟩)
  have gv := gv0.1
  have gs := gs0.1
  have xv := gv.1.1.2
  have ys := fw l true (by omega : c ≠ x) (by omega : c ≠ y) gs.1.1.1 ms
  have ds := fw l true (by omega : c ≠ y) (by omega : c ≠ d) gs.2.1 ys
  have dv := (localVM l (by omega) (by omega) rs xv gs.1.1.2).mpr ds
  obtain ⟨gz,jz⟩ := active l xj xk rz xv gv0.2
  have mz : f.m x c z := fw l true (by omega : c ≠ d) (by omega : c ≠ x) edx
    ((localVM l (by omega) (by omega) rz xv gz).mp dv)
  have rd := (localRel l b (by omega) (Ne.symm ux) rz xv gz).mp ((rfe b d u v).mp gv.2.2)
  have rx := fw l b (by omega : u ≠ d) ux edx rd
  obtain ⟨t,rt,mt,rx'⟩ := t_raw l (.both (.mem x c) (rf b x u)) x z gz xj xk jz
      ⟨mz,(rfe b x u z).mpr rx⟩
  obtain ⟨o,ro,no,_⟩ := ps t rt mt
  have dt := (ed t).mpr (fun hn => False.elim (hn rx'))
  have jt := (active l xj xk rt gz jz).2
  obtain ⟨do',jo⟩ := active l (by omega) (by omega) ro dt jt
  have rr := (localRel l b (by omega) (by omega) ro dt do').mp ((rfe _ _ _ _).mp rx')
  exact (ec o jo no).1.1.2.1 ((rfe _ _ _ _).mpr rr)

def path (f : Frame W) : List Nat → W → W → Prop
  | [], w, v => w = v
  | i::is, w, v => ∃ t, f.r i w t ∧ path f is t v

def back : List Nat → Form → Form
  | [], p => p
  | i::is, p => back is (.dia i p)

theorem evback (l : Laws f) (is : List Nat) (p : Form) (w : W) :
    ev f (back is p) w ↔ ∃ v, path f is v w ∧ ev f p v := by
  induction is generalizing p with
  | nil => simp [back, path]
  | cons i is ih =>
    rw [back,ih]
    constructor
    · rintro ⟨t,h,u,r,e⟩
      exact ⟨u,⟨t,l.sym r,h⟩,e⟩
    · rintro ⟨u,⟨t,r,h⟩,e⟩
      exact ⟨t,h,u,l.sym r,e⟩


def Safe (l : Laws f) (j k i : Nat) : Prop := Good l i ∧ i ≠ j ∧ i ≠ k

def SafePath (l : Laws f) (j k : Nat) (is : List Nat) := ∀ i ∈ is, Safe l j k i

theorem pathvm (l : Laws f) (b : Bool) {x u is w v j k}
    (ix : x ∉ is) (iu : u ∉ is) (r : path f is w v) (good : SafePath l j k is) :
    rel f b x u w ↔ rel f b x u v := by
  induction is generalizing w with
  | nil => unfold path at r; rw [r]
  | cons i is ih =>
    obtain ⟨t,h,h'⟩ := r
    simp only [List.mem_cons, not_or] at ix iu
    have gi := (good i (by simp)).1
    exact (localRel l b (Ne.symm ix.1) (Ne.symm iu.1) h (gi _) (gi _)).trans
      (ih ix.2 iu.2 h' (fun a ha => good a (by simp [ha])))

theorem keep (l : Laws f) {is w v j k} (r : path f is w v) (good : SafePath l j k is)
    (mw : f.m j k w) : f.m j k v := by
  have hj : j ∉ is := fun h => (good j h).2.1 rfl
  have hk : k ∉ is := fun h => (good k h).2.2 rfl
  exact (pathvm l true hj hk r good).mp mw

theorem congrPath (l : Laws f) (b : Bool) {x y u is w v j k}
    (ux : u ≠ x) (uy : u ≠ y) (ix : x ∉ is) (iy : y ∉ is)
    (r : path f is w v) (e : f.e x y w) (gx : ev f (l.form x) w) (xj : x ≠ j)
    (xk : x ≠ k) (mw : f.m j k w) (good : SafePath l j k is) :
    rel f b x u v ↔ rel f b y u v := by
  by_cases iu : u ∈ is
  case neg =>
    exact (pathvm l b ix iu r good).symm.trans
      ((bilateral l b ux uy e gx xj xk mw).trans (pathvm l b iy iu r good))
  let guard := Form.both (.eq x y) (l.form x)
  let p := back is guard
  have pv : ev f p v := (evback l is guard v).mpr ⟨w,r,e,gx⟩
  obtain ⟨z,hz,zp⟩ := l.rich p (max (x+y+u+j+k) (is.foldr max 0))
  have iz : z ∉ is := by
    have h : ∀ a ∈ is, a ≤ is.foldr max 0 := by
      suffices ∀ xs : List Nat, ∀ a ∈ xs, a ≤ xs.foldr max 0 from this is
      intro xs
      induction xs with
      | nil => simp
      | cons i is ih =>
        intro a ha
        rw [List.foldr]
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih _ ha) (Nat.le_max_right _ _)
    exact fun h0 => by have := h z h0; omega
  obtain ⟨t,rt,ez⟩ := copy l u z (keep l r good mw)
  have zv := (zp v).mpr pv
  obtain ⟨zt,mt⟩ := active l (by omega) (by omega) rt zv (keep l r good mw)
  obtain ⟨s,rs,es,gs⟩ := (evback l is guard t).mp ((zp t).mp zt)
  have ms : f.m j k s := by
    have hj : j ∉ is := fun h => (good j h).2.1 rfl
    have hk : k ∉ is := fun h => (good k h).2.2 rfl
    exact (pathvm l true hj hk rs good).mpr mt
  obtain ⟨ug,uj,uk⟩ := good u iu
  have move : ∀ a, a ≠ u → a ≠ z → a ∉ is → (rel f b a u v ↔ rel f b a z s) := by
    intro a au az ia
    refine (localRel l b (Ne.symm az) (by omega) rt zv zt).trans (Iff.trans ?_ (pathvm l b ia iz rs good).symm)
    cases b
    · exact bilateral l true au az ez (ug _) uj uk mt
    · exact bilateral l false au az ez (ug _) uj uk mt
  exact (move x (Ne.symm ux) (by omega) ix).trans
    ((bilateral l b (by omega : z ≠ x) (by omega : z ≠ y) es gs xj xk ms).trans
      (move y (Ne.symm uy) (by omega) iy).symm)

theorem appendStep {is w v t i} (r : path f is w v) (s : f.r i v t) :
    path f (is ++ [i]) w t := by
  induction is generalizing w with
  | nil => unfold path at r; exact ⟨t,r.symm ▸ s,rfl⟩
  | cons j is ih =>
    obtain ⟨u,h,k⟩ := r
    exact ⟨u,h,ih k⟩

inductive Pure where
  | bot
  | mem (i j : Nat)
  | imp (p q : Pure)
  | box (i : Nat) (p : Pure)

def Pure.form : Pure → Form
  | .bot => .bot
  | .mem i j => .mem i j
  | .imp p q => .imp p.form q.form
  | .box i p => .box i p.form

def Pure.ok : Pure → Prop
  | .bot => True
  | .mem i j => i ≠ j
  | .imp p q => p.ok ∧ q.ok
  | .box _ p => p.ok

def Pure.fresh (x : Nat) : Pure → Prop
  | .bot => True
  | .mem i j => i ≠ x ∧ j ≠ x
  | .imp p q => p.fresh x ∧ q.fresh x
  | .box i p => i ≠ x ∧ p.fresh x

def Pure.noFree (x : Nat) : Pure → Prop
  | .bot => True
  | .mem i j => i ≠ x ∧ j ≠ x
  | .imp p q => p.noFree x ∧ q.noFree x
  | .box i p => i = x ∨ p.noFree x

def Pure.sub (x y : Nat) : Pure → Pure
  | .bot => .bot
  | .mem i j => .mem (if i = x then y else i) (if j = x then y else j)
  | .imp p q => .imp (p.sub x y) (q.sub x y)
  | .box i p => .box i (if i = x then p else p.sub x y)

def Pure.depth : Pure → Nat
  | .bot | .mem _ _ => 0
  | .imp p q => p.depth + q.depth + 1
  | .box _ p => p.depth + 1


def Pure.safe (l : Laws f) (j k : Nat) : Pure → Prop
  | .bot | .mem _ _ => True
  | .imp a b => Pure.safe l j k a ∧ Pure.safe l j k b
  | .box i p => Safe l j k i ∧ Pure.safe l j k p

theorem subSafe (l : Laws f) {j k} (p : Pure) (i z : Nat)
    (h : p.safe l j k) : (p.sub i z).safe l j k := by
  induction p with
  | bot => trivial
  | mem => trivial
  | imp a b ha hb => exact ⟨ha h.1,hb h.2⟩
  | box r p hp =>
    simp only [Pure.sub,Pure.safe]; exact ⟨h.1,by split; exact h.2; exact hp h.2⟩

def Joint (l : Laws f) (j k x y : Nat) (w : W) :=
  (f.e x y w ∧ ev f (l.form x) w ∧ x ≠ j ∧ x ≠ k) ∨
  (f.e y x w ∧ ev f (l.form y) w ∧ y ≠ j ∧ y ≠ k)

theorem pureCong (l : Laws f) {x y is w v j k} (p : Pure) (ok : p.ok) (fy : p.fresh y)
    (ix : x ∉ is) (iy : y ∉ is) (r : path f is w v) (e : Joint l j k x y w)
    (mw : f.m j k w) (sg : SafePath l j k is) (sp : p.safe l j k) :
    ev f p.form v ↔ ev f (p.sub x y).form v := by
  induction p generalizing is v with
  | bot => exact Iff.rfl
  | mem i j =>
    have cmp : ∀ b u, u ≠ x → u ≠ y → (rel f b x u v ↔ rel f b y u v) := by
      intro b u ux uy
      rcases e with e|e
      · exact congrPath l b ux uy ix iy r e.1 e.2.1 e.2.2.1 e.2.2.2 mw sg
      · exact (congrPath l b uy ux iy ix r e.1 e.2.1 e.2.2.1 e.2.2.2 mw sg).symm
    simp only [Pure.ok,Pure.fresh] at ok fy
    simp only [Pure.sub,Pure.form,ev]
    by_cases hi : i = x
    · subst i; rw [ite_eq_left rfl,ite_eq_right (Ne.symm ok)]
      exact cmp true j (Ne.symm ok) fy.2
    · rw [ite_eq_right hi]
      by_cases hj : j = x
      · subst j; rw [ite_eq_left rfl]; exact cmp false i hi fy.1
      · simp [hj]
  | imp p q hp hq =>
    exact imp_congr (hp ok.1 fy.1 ix iy r sg sp.1) (hq ok.2 fy.2 ix iy r sg sp.2)
  | box i p ih =>
    simp only [Pure.sub,Pure.form,ev]
    by_cases hi : i = x
    · simp [hi]
    rw [ite_eq_right hi]
    have next : SafePath l j k (is ++ [i]) := by
      intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha|rfl
      · exact sg _ ha
      · exact sp.1
    exact forall_congr' fun t => imp_congr_right fun h =>
      ih ok fy.2 (by simp [ix,Ne.symm hi]) (by simp [iy,Ne.symm fy.1]) (appendStep r h) next sp.2

def Pure.lim : Pure → Nat
  | .bot => 0
  | .mem x y => x+y
  | .imp p q => p.lim+q.lim
  | .box i p => p.lim+i

theorem pfresh (p : Pure) {z} (hz : p.lim < z) : p.fresh z := by
  induction p with
  | bot => exact True.intro
  | mem a b => rw [Pure.lim] at hz; exact ⟨by omega,by omega⟩
  | imp a b ha hb =>
    rw [Pure.lim] at hz; exact ⟨ha (by omega),hb (by omega)⟩
  | box i p ih => rw [Pure.lim] at hz; exact ⟨by omega,ih (by omega)⟩

theorem nfFresh {p : Pure} {i} (h : p.fresh i) : p.noFree i := by
  induction p with
  | bot => exact True.intro
  | mem a b => exact h
  | imp a b ha hb => exact ⟨ha h.1,hb h.2⟩
  | box j p ih => exact Or.inr (ih h.2)

theorem subFacts (p : Pure) (i z : Nat) (ok : p.ok) (fr : p.fresh z) (iz : i ≠ z) :
    (p.sub i z).ok ∧ (p.sub i z).depth = p.depth ∧ (p.sub i z).noFree i ∧
    (∀ x, x ≠ z → p.noFree x → (p.sub i z).noFree x) := by
  induction p with
  | bot => exact ⟨True.intro,rfl,True.intro,fun _ _ _ => True.intro⟩
  | mem a b =>
    by_cases ha : a = i
    · have hb : b ≠ i := fun h => ok (ha.trans h.symm)
      rw [Pure.sub,ite_eq_left ha,ite_eq_right hb]
      exact ⟨Ne.symm fr.2,rfl,⟨Ne.symm iz,hb⟩,fun _ hx h => ⟨Ne.symm hx,h.2⟩⟩
    · by_cases hb : b = i
      · rw [Pure.sub,ite_eq_right ha,ite_eq_left hb]
        exact ⟨fr.1,rfl,⟨ha,Ne.symm iz⟩,fun _ hx h => ⟨h.1,Ne.symm hx⟩⟩
      · rw [Pure.sub,ite_eq_right ha,ite_eq_right hb]
        exact ⟨ok,rfl,⟨ha,hb⟩,fun _ _ h => h⟩
  | imp p q hp hq =>
    obtain ⟨a,b,c,d⟩ := hp ok.1 fr.1
    obtain ⟨s,t,u,v⟩ := hq ok.2 fr.2
    exact ⟨⟨a,s⟩,by rw [Pure.sub,Pure.depth,Pure.depth,b,t],⟨c,u⟩,fun x h k => ⟨d x h k.1,v x h k.2⟩⟩
  | box j p ih =>
    obtain ⟨a,b,c,d⟩ := ih ok fr.2
    by_cases h : j = i
    · rw [Pure.sub,ite_eq_left h]
      exact ⟨ok,rfl,Or.inl h,fun _ _ k => k⟩
    · rw [Pure.sub,ite_eq_right h]
      exact ⟨a,by rw [Pure.depth,Pure.depth,b],Or.inr c,fun x k u => u.imp_right (d x k)⟩



def Stay (l : Laws f) (a b i : Nat) (p : Form) : Prop :=
  ∀ {w v}, f.r i w v → f.m a b w → ev f (l.form i) w → ev f p w → ev f p v

theorem vacBound (l : Laws f) (a b n : Nat) (p : Pure) (i : Nat)
    (ok : p.ok) (fr : p.noFree i) (sp : p.safe l a b)
    (ia : i ≠ a) (ib : i ≠ b) (hm : p.depth < n) : Stay l a b i p.form := by
  induction n generalizing p i with
  | zero => exact False.elim ((Nat.not_lt_zero _) hm)
  | succ n ih =>
    intro w v r mw iw e
    obtain ⟨iv,mv⟩ := active l ia ib r iw mw
    cases p with
    | bot => exact e
    | mem x y => exact (localVM l (Ne.symm fr.1) (Ne.symm fr.2) r iw iv).mp e
    | imp g h =>
      rw [Pure.depth] at hm
      intro gv
      have h0 : g.depth + h.depth < n := Nat.lt_of_succ_lt_succ hm
      have gw := ih g i ok.1 fr.1 sp.1 ia ib (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h0)
        (l.sym r) mv iv gv
      exact ih h i ok.2 fr.2 sp.2 ia ib (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h0) r mw iw (e gw)
    | box j p =>
      rw [Pure.depth] at hm
      have pN := Nat.lt_of_succ_lt_succ hm
      obtain ⟨⟨gj,ja,jb⟩,ps⟩ := sp
      intro u h
      apply l.dne
      intro np
      have mu := (vm l gj ja jb h).mp mv
      let g := Form.imp (.neg p.form) (.dia j (.both (l.form i) (.dia i (.box j p.form))))
      have gu : ev f g u := fun _ => ⟨v,l.sym h,iv,w,l.sym r,e⟩
      obtain ⟨z,hz,ez⟩ := l.rich g (p.lim+i+j+a+b)
      have fz : p.fresh z := pfresh p (by omega)
      obtain ⟨d,hd,ed⟩ := copy l j z mu
      have zu := (ez u).mpr gu
      obtain ⟨zd,md⟩ := active l (by omega) (by omega) hd zu mu
      have nd : ¬ev f p.form d :=
        fun k => np (ih p z ok (nfFresh fz) ps (by omega) (by omega) pN (l.sym hd) md zd k)
      have eq1 := pureCong l p ok fz (is:=[]) (by simp) (by simp) (w:=d) (v:=d) rfl
        (Or.inl ⟨ed,gj d,ja,jb⟩) md (by simp [SafePath]) ps
      let q := p.sub j z
      have nqd : ¬ev f q.form d := fun k => nd (eq1.mpr k)
      obtain ⟨qok,qd,qj,qi⟩ := subFacts p j z ok fz (by omega)
      have qi' : q.noFree i := by
        rcases fr with h0|h0
        · subst i; exact qj
        · exact qi i (by omega) h0
      have qs := subSafe l p j z ps
      have qN : q.depth < n := qd.symm ▸ pN
      have sqi : Stay l a b i q.form := ih q i qok qi' qs ia ib qN
      have sqj : Stay l a b j q.form := ih q j qok qj qs ja jb qN
      obtain ⟨s,rs,si,t,rt,tt⟩ := (ez d).mp zd nd
      have ms := (vm l gj ja jb rs).mp md
      obtain ⟨ti,mt⟩ := active l ia ib rt si ms
      obtain ⟨y,ry,ey⟩ := copy l z j mt
      have py : ev f p.form y := tt y ry
      have my := (vm l gj ja jb ry).mp mt
      -- The new guard is automatically true at this final copy exactly when p is true.
      have zy : ev f (l.form z) y := (ez y).mpr (fun hn => False.elim (hn py))
      have eq2 := pureCong l p ok fz (is:=[]) (by simp) (by simp) (w:=y) (v:=y) rfl
        (Or.inr ⟨ey,zy,by omega,by omega⟩) my (by simp [SafePath]) ps
      have qt := sqj (l.sym ry) my (gj _) (eq2.mp py)
      have qss := sqi (l.sym rt) mt ti qt
      exact nqd (sqj (l.sym rs) ms (gj _) qss)

theorem vacuity (l : Laws f) (a b : Nat) (p : Pure) (i : Nat) (ok : p.ok)
    (fr : p.noFree i) (sp : p.safe l a b) (ia : i ≠ a) (ib : i ≠ b) :
    Stay l a b i p.form := vacBound l a b (p.depth+1) p i ok fr sp ia ib (by omega)

theorem T (l : Laws f) {a b i} (p : Pure) (ok : p.ok) (sp : p.safe l a b)
    (gi : Safe l a b i) (w : W) (mw : f.m a b w) :
    (∀ t, f.r i w t → ev f p.form t) → ev f p.form w := by
  intro h
  apply l.dne
  intro np
  let g := Form.imp (.neg p.form) (.box i p.form)
  obtain ⟨z,hz,ez⟩ := l.rich g (p.lim+i+a+b)
  have fz : p.fresh z := pfresh p (by omega)
  have zw := (ez w).mpr (fun _ => h)
  obtain ⟨d,hd,ed⟩ := copy l i z mw
  obtain ⟨zd,md⟩ := active l (by omega) (by omega) hd zw mw
  have nd : ¬ev f p.form d :=
    fun k => np (vacuity l a b p z ok (nfFresh fz) sp (by omega) (by omega) (l.sym hd) md zd k)
  have eq1 := pureCong l p ok fz (is:=[]) (by simp) (by simp) (w:=d) (v:=d) rfl
    (Or.inl ⟨ed,gi.1 d,gi.2⟩) md (by simp [SafePath]) sp
  obtain ⟨y,ry,ey⟩ := copy l z i md
  have py : ev f p.form y := (ez d).mp zd nd y ry
  have my := (vm l gi.1 gi.2.1 gi.2.2 ry).mp md
  have zy : ev f (l.form z) y := (ez y).mpr (fun hn => False.elim (hn py))
  have eq2 := pureCong l p ok fz (is:=[]) (by simp) (by simp) (w:=y) (v:=y) rfl
    (Or.inr ⟨ey,zy,by omega,by omega⟩) my (by simp [SafePath]) sp
  obtain ⟨qok,_,qi,_⟩ := subFacts p i z ok fz (by omega)
  exact nd (eq1.mpr (vacuity l a b _ i qok qi (subSafe l p i z sp)
    gi.2.1 gi.2.2 (l.sym ry) my (gi.1 _) (eq2.mp py)))

theorem commute (l : Laws f) {a b x y} (p : Pure) (ok : p.ok) (sp : p.safe l a b)
    (gx : Safe l a b x) (gy : Safe l a b y) (w : W) (mw : f.m a b w) :
    ev f (.box x (.box y p.form)) w → ev f (.box y (.box x p.form)) w := by
  intro e v rv t rt
  have h := vacuity l a b (.box x (.box y p)) y ok (Or.inr (Or.inl rfl))
    ⟨gx,gy,sp⟩ gy.2.1 gy.2.2 rv mw (gy.1 w) e
  have mv := (vm l gy.1 gy.2.1 gy.2.2 rv).mp mw
  have mt := (vm l gx.1 gx.2.1 gx.2.2 rt).mp mv
  exact T l p ok sp gy t mt (h t rt)

#print axioms copy
#print axioms popSelf
#print axioms protectedWitness
#print axioms t_raw
#print axioms active
#print axioms T
#print axioms bilateral
#print axioms congrPath
#print axioms pureCong
#print axioms vacuity
#print axioms commute
end Chime
