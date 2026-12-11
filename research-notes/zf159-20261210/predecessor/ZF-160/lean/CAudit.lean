/- Interpret the actual ChimeCmd.G in arbitrary symmetric frames.
   Constant 2 is bottom. No constraint on raw diagonal atoms. -/
import CJoin
import CMarker
namespace ChimeAudit
open Chime
variable {W : Type} {f : Frame W}
set_option maxHeartbeats 1300000

structure Raw (f : Frame W) where
  dne : ∀ p : Prop, (¬¬p) → p
  sym : ∀ {i w v}, f.r i w v → f.r i v w
  ax0 : ∀ w, f.v 0 w
  bot : ∀ i w, f.v (ChimeCmd.D i) w ↔ False
  imp : ∀ i j w, f.v (ChimeCmd.I i j) w ↔ (f.v i w → f.v j w)
  box : ∀ i j w, f.v (ChimeCmd.Q i j) w ↔ ∀ v, f.r i w v → f.v j v
  mem : ∀ {i j}, i ≠ j → ∀ w, f.v (ChimeCmd.M i j) w ↔ ¬f.m i j w
  diag : ∀ i w, ¬f.m i i w
  equ : ∀ {i j}, i ≠ j → ∀ w, f.v (ChimeCmd.E i j) w ↔ ¬f.e i j w
  refl : ∀ i w, f.e i i w
  g : ∀ c y x, c ≠ y → c ≠ x → ∀ w, f.v (ChimeCmd.G c y x) w

def enc : Form → Nat
  | .raw i => i
  | .bot => ChimeCmd.D 0
  | .mem x y => if x=y then ChimeCmd.D 0 else ChimeCmd.N 0 (ChimeCmd.M x y)
  | .eq x y => if x=y then 0 else ChimeCmd.N 0 (ChimeCmd.E x y)
  | .imp p q => ChimeCmd.I (enc p) (enc q)
  | .box i p => ChimeCmd.Q i (enc p)
  | .dia i p => ChimeCmd.N 0 (ChimeCmd.Q i (ChimeCmd.N 0 (enc p)))
  | .both p q => ChimeCmd.N 0 (ChimeCmd.I (enc p) (ChimeCmd.N 0 (enc q)))
  | .neg p => ChimeCmd.N 0 (enc p)

theorem encOk (l : Raw f) (p : Form) (w : W) : f.v (enc p) w ↔ ev f p w := by
  induction p generalizing w with
  | raw => exact Iff.rfl
  | bot => exact l.bot 0 w
  | mem x y =>
    by_cases h : x=y
    · subst x; simp only [enc,ev,↓reduceIte,l.bot];exact ⟨False.elim,l.diag _ _⟩
    simp only [enc,ev,h,↓reduceIte,ChimeCmd.N,l.imp,l.mem h,l.bot]
    exact ⟨l.dne _,fun g k => k g⟩
  | eq x y =>
    by_cases e : x=y
    · subst y; simp only [enc,ev,↓reduceIte]; exact ⟨fun _ => l.refl _ _,fun _ => l.ax0 _⟩
    simp only [enc,e,↓reduceIte,ev,ChimeCmd.N,l.imp,l.equ e,l.bot]
    exact ⟨l.dne _,fun h k => k h⟩
  | imp a b ha hb => simp only [enc,ev,l.imp,ha,hb]
  | box i p hp => simp only [enc,ev,l.box,hp]
  | neg p hp => simp only [enc,ev,ChimeCmd.N,l.imp,l.bot,hp]
  | dia i p hp =>
    simp only [enc,ev,ChimeCmd.N,l.imp,l.box,l.bot,hp]
    constructor
    · intro h; apply l.dne; intro k; exact h (fun u r a => k ⟨u,r,a⟩)
    · rintro ⟨u,r,a⟩ h; exact h u r a
  | both a b ha hb =>
    simp only [enc,ev,ChimeCmd.N,l.imp,l.bot,ha,hb]
    exact ⟨fun h => ⟨l.dne _ (fun k => h (fun a _ => k a)),
      l.dne _ (fun k => h (fun _ b => k b))⟩, fun h k => k h.1 h.2⟩

theorem proven (l : Raw f) {n : Nat} (h : ChimeCmd.Proof ChimeCmd.raw n) : ∀ w, f.v n w := by
  induction h with
  | zero => exact l.ax0
  | a7 p r s u _ =>
    intro w
    change f.v (ChimeCmd.cAxA7SwA p r s u) w
    simp only [ChimeCmd.cAxA7SwA,l.imp]
    intro z y _
    exact l.dne _ (fun t => t (y (z (fun x => (t x).elim))))
  | a16 p d i =>
    intro w
    change f.v (ChimeCmd.A16 p d i) w
    simp only [ChimeCmd.A16,ChimeCmd.N,l.imp,l.box,l.bot]
    intro z o
    apply l.dne
    intro nd
    exact o (fun v r => z v r (fun y => (nd (y w (l.sym r))).elim))
  | g c y x cy cx => exact l.g c y x cy cx
  | mp _ _ h k => exact fun w => (l.imp _ _ w).mp (h w) (k w)
  | gen i _ h => exact fun w => (l.box _ _ w).mpr (fun v _ => h v)

theorem project (l : Raw f) {c x y : Nat} (cx : c ≠ x) (cy : c ≠ y) (w : W) :
    f.v (ChimeCmd.VM c x y) w ∧ f.v (ChimeCmd.A34 c x y) w ∧
      ¬f.v (ChimeCmd.Q c (ChimeCmd.Q x (ChimeCmd.I (ChimeCmd.P c x y) (ChimeCmd.I (ChimeCmd.B c x) (ChimeCmd.E y x))))) w := by
  have e := proven l (ChimeCmd.core c x y cx cy) w
  simp only [ChimeCmd.K,ChimeCmd.N,l.imp,l.bot] at e
  exact ⟨l.dne _ (fun k => e (fun _ a => False.elim (k a))),
    l.dne _ (fun k => e (fun v _ => False.elim (k v))),fun h => e (fun _ _ => h)⟩

theorem readB (l : Raw f) {c x : Nat} (cx : c ≠ x) (w : W) :
    f.v (ChimeCmd.B c x) w ↔ B f x c (fun v => ¬f.v c v) w := by
  simp only [ChimeCmd.B,l.box,l.imp,l.mem (Ne.symm cx),B]
  constructor
  · intro h u r n; apply l.dne; intro k
    apply n
    apply h u r
    intro v s p
    apply l.dne
    intro g
    exact g (p (fun m => False.elim (k ⟨v,s,g,m⟩)))
  · intro h u r g; apply l.dne; intro n
    obtain ⟨v,s,t,m⟩ := h u r n
    exact t (g v s (fun nm => False.elim (nm m)))

theorem readP (l : Raw f) {c x y : Nat} (cx : c ≠ x) (cy : c ≠ y) (w : W) :
    f.v (ChimeCmd.P c x y) w ↔ P f x y c (fun v => ¬f.v c v) w := by
  simp only [ChimeCmd.P,ChimeCmd.Y,ChimeCmd.J,l.box,l.imp,l.mem (Ne.symm cx),l.mem cx,l.mem cy,readB l cx,P,U]
  constructor
  · intro h u r m; apply l.dne; intro k
    apply h u r _ m
    intro v s g
    apply l.dne
    intro nv
    exact k ⟨v,s,nv,fun t rt j => g t rt (fun i ri nx yy => nx (j i ri yy))⟩
  · intro h u r a m
    obtain ⟨v,s,n,g⟩ := h u r m
    exact n (a v s (fun t rt j => g t rt (fun i ri yy => l.dne _ (fun nx => j i ri nx yy))))

theorem packed (l : Raw f) {c x y : Nat} (cx : c ≠ x) (cy : c ≠ y) (w : W) :
    ∃ v, f.r c w v ∧ ∃ z, f.r x v z ∧ B f x c (fun u => ¬f.v c u) z ∧ P f x y c (fun u => ¬f.v c u) z ∧
      f.e y x z ∧ ¬f.v (ChimeCmd.R x y) v := by
  have h := (project l cx cy w).2.2
  simp only [l.box,l.imp,readB l cx,readP l cx cy] at h
  apply l.dne
  intro k
  apply h
  intro v r z s p b
  apply l.dne
  intro ne
  have e : f.e y x z := by
    by_cases h : y=x
    · subst y;exact l.refl _ _
    exact l.dne _ (fun k => ne ((l.equ h z).mpr k))
  exact k ⟨v,r,z,s,b,p,e,fun no => ne ((l.box _ _ _).mp no z s)⟩

theorem activeRaw (l : Raw f) {x y i w v} (ix : i ≠ x) (iy : i ≠ y)
    (r : f.r i w v) (iw : f.v i w) (m : f.m x y w) : f.v i v ∧ f.m x y v := by
  by_cases xy : x = y
  · subst x; exact (l.diag _ _ m).elim
  have z := (project l ix iy v).1
  simp only [ChimeCmd.VM,l.imp,l.box,l.mem xy] at z
  exact ⟨l.dne _ (fun nv => z (fun t => (nv t).elim) w (l.sym r) iw m),
    l.dne _ (fun nm => z (fun _ => nm) w (l.sym r) iw m)⟩

theorem bigI (k n : Nat) : k + 4 ≤ ChimeCmd.I k n := by
  unfold ChimeCmd.I; have := ChimeCmd.pair_bounds n k; omega
theorem bigQ (k n : Nat) : k + 5 ≤ ChimeCmd.Q k n := by
  unfold ChimeCmd.Q; have := ChimeCmd.pair_bounds k n; omega

def t (n : Nat) := ChimeCmd.I (ChimeCmd.Q n 0) (ChimeCmd.Q n 0)
theorem big (n : Nat) : n + 9 ≤ t n := by
  unfold t; have := bigQ n 0; have := bigI (ChimeCmd.Q n 0) (ChimeCmd.Q n 0); omega
theorem tt (l : Raw f) (n : Nat) (w : W) : f.v (t n) w := (l.imp _ _ w).mpr (fun h => h)

theorem nocopyFail (l : Raw f) (x y : Nat) {j k : Nat} {w : W} (m : f.m j k w) : ¬f.v (ChimeCmd.R y x) w := by
  let c := ChimeCmd.I (t (x+y+j+k)) (ChimeCmd.R y x)
  have hc : x+y+j+k+13 ≤ c := by
    unfold c; have := big (x+y+j+k); have := bigI (t (x+y+j+k)) (ChimeCmd.R y x); omega
  obtain ⟨v,r,_,_,_,_,_,h⟩ := packed l (by omega : c ≠ y) (by omega : c ≠ x) w
  intro z
  have cw : f.v c w := (l.imp _ _ w).mpr (fun _ => z)
  exact h ((l.imp _ _ v).mp (activeRaw l (by omega) (by omega) r cw m).1 (tt l _ v))

theorem gen_copy (l : Raw f) (x y : Nat) {j k : Nat} {w : W} (m : f.m j k w) : ∃ v, f.r y w v ∧ f.e x y v := by
  apply l.dne
  intro h
  have bad := nocopyFail l x y m
  apply bad
  apply (l.box _ _ _).mpr
  intro v r
  by_cases xy : x=y
  · subst x; exact False.elim (h ⟨v,r,l.refl _ _⟩)
  exact (l.equ xy v).mpr (fun e => h ⟨v,r,e⟩)

def laws (l : Raw f) : Laws f where
  form i := .raw i
  dne _ _ := l.dne _
  sym := l.sym
  cp := gen_copy l
  diagonal := l.diag
  move := activeRaw l
  outgoing := by
    intro x y u w ux uy e
    by_cases h : x=y
    · subst y;exact fun g => g
    have hh := (project l uy ux w).2.1
    simp only [ChimeCmd.A34,ChimeCmd.J,ChimeCmd.N,l.imp,l.mem uy,l.mem ux,l.mem (Ne.symm ux),l.mem (Ne.symm uy),l.equ h,l.bot] at hh
    exact fun g => l.dne _ (fun k => hh (fun _ p _ => p k g) e)
  incoming := by
    intro x y u w ux uy e
    by_cases h : x=y
    · subst y;exact fun g => g
    have hh := (project l uy ux w).2.1
    simp only [ChimeCmd.A34,ChimeCmd.J,ChimeCmd.N,l.imp,l.mem uy,l.mem ux,l.mem (Ne.symm ux),l.mem (Ne.symm uy),l.equ h,l.bot] at hh
    exact fun g => l.dne _ (fun k => hh (fun p _ _ => p k g) e)
  rich p k := by
    let n := ChimeCmd.I (t k) (enc p)
    have hn : k+13 ≤ n := by
      unfold n; have := big k; have := bigI (t k) (enc p); omega
    refine ⟨n,by omega,?_⟩
    intro w
    exact (l.imp _ _ _).trans ⟨fun h => (encOk l p w).mp (h (tt l k w)),
      fun h _ => (encOk l p w).mpr h⟩
  raw c x d cx cd w := by
    obtain ⟨v,r,z,s,b,h,e,_⟩ := packed l cx cd w
    exact ⟨v,r,z,s,b,h,e⟩

#print axioms encOk
#print axioms proven
#print axioms packed
#print axioms nocopyFail
#print axioms activeRaw
#print axioms laws
end ChimeAudit
