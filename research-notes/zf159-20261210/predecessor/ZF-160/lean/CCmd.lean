import Init

/- Two syntactic guards and three axiom schemes.  The da case (dd=false) agrees
with the double comparator.  The extra field remains mandatory exactly on the a=d arm. -/
namespace ChimeCmd

def C (a b : Nat) := (a+b)*(a+b+1)/2+b
def I (t q : Nat) := 4*C q t + 4
def Q (i t : Nat) := 4*C i t + 5
theorem notImp (t q : Nat) : 0 ≠ I t q := by unfold I; omega
theorem diff (i x t q : Nat) : Q i x ≠ I t q := by unfold Q I; omega

structure Schemes where
  a16 : Nat → Nat → Nat → Nat
  a7 : Nat → Nat → Nat → Nat → Nat
  g : Nat → Nat → Nat → Nat

variable (F : Schemes)

inductive Proof : Nat → Prop where
 | zero : Proof 0
 | a16 (a d h) : Proof (F.a16 a d h)
 | a7 (a d h u) : u ≤ d → Proof (F.a7 a d h u)
 | g (a d h) : a ≠ d → a ≠ h → Proof (F.g a d h)
 | mp {t q} : Proof (I t q) → Proof t → Proof q
 | gen (i) {t} : Proof t → Proof (Q i t)

structure Mem where
  t : Nat
  h : Nat
  d : Nat
  w : List Nat

inductive Cmd where
 | sh
 | mp (x : Nat)
 | ax (a x y : Nat) (extra : Option Nat)
open Cmd

def top (w : List Nat) := w.headD 0

/-- Continue through any halt. The predicate Trip records the actual halt. -/
def go (c : Cmd) (m : Mem) : Mem :=
 match c with
 | sh => ⟨m.h, top m.w, m.d, m.w.tail⟩
 | mp x =>
    let q := m.d + x
    if m.h = I m.t q then ⟨0,q,q,0 :: m.w⟩
    else ⟨0,top m.w,q,m.w.tail⟩
 | ax a x y e =>
    let d := m.d + x
    let h := m.h + y
    let w := F.a7 a d h m.d :: Q m.d m.h :: m.t :: m.w
    if a = d then ⟨0, F.a16 a d h, e.getD 0, w⟩
    else ⟨0,0,0,(if a = h then 0 else F.g a d h) :: F.a16 a d h :: w⟩

def Fits (c : Cmd) (m : Mem) : Prop :=
 match c with
 | ax a x _ e => match e with | none => a ≠ m.d+x | some _ => a=m.d+x
 | _ => True

def Trip (dd : Bool) (c : Cmd) (m : Mem) : Prop :=
 match c with
 | sh => m.t+m.h = 1
 | mp x => dd = true ∧ m.h = I m.t (m.d+x) ∧ m.d+x = 1
 | ax .. => False

def Exec : List Cmd → Mem → Mem → Prop
 | [], m, n => m = n
 | c :: p, m, n => Fits c m ∧ Exec p (go F c m) n

def Hit (dd : Bool) : List Cmd → Mem → Prop
 | [], _ => False
 | c :: p, m => Trip dd c m ∨ Hit dd p (go F c m)

def Good (m : Mem) : Prop :=
 Proof F m.t ∧ Proof F m.h ∧ ∀ z ∈ m.w, Proof F z

theorem goodTop {w : List Nat} (hw : ∀ z ∈ w, Proof F z) :
    Proof F (top w) ∧ ∀ z ∈ w.tail, Proof F z := by
  cases w with
  | nil => exact ⟨.zero, by simp⟩
  | cons h l =>
    exact ⟨hw h (by simp), fun z hz => hw z (List.mem_cons_of_mem _ hz)⟩

theorem sound {m : Mem} (hm : Good F m) (c : Cmd) (dd : Bool) :
    Good F (go F c m) ∧ (Trip dd c m → Proof F 1) := by
  obtain ⟨ht,hh,hw⟩ := hm
  have ⟨hp,hw'⟩ := goodTop F hw
  cases c with
  | sh =>
    refine ⟨⟨hh,hp,hw'⟩, ?_⟩
    intro h
    change m.t+m.h = 1 at h
    rcases (show m.t = 1 ∨ m.h = 1 by omega) with h1|h1
    · exact h1 ▸ ht
    · exact h1 ▸ hh
  | mp x =>
    constructor
    · simp only [go]
      split
      · rename_i he
        exact ⟨.zero,.mp (he ▸ hh) ht,by simpa using And.intro (Proof.zero (F := F)) hw⟩
      · exact ⟨.zero,hp,hw'⟩
    · rintro ⟨_,he,hq⟩
      exact hq ▸ (Proof.mp (he ▸ hh : Proof F (I m.t (m.d + x))) ht)
  | ax a x y e =>
    refine ⟨?_,False.elim⟩
    have h7 := Proof.a7 (F := F) a (m.d+x) (m.h+y) m.d (Nat.le_add_right ..)
    have hg : Proof F (if a = m.h+y then 0 else F.g a (m.d+x) (m.h+y)) ∨ a = m.d+x := by
      by_cases had : a = m.d+x
      · exact .inr had
      left
      split
      · exact .zero
      · exact .g a _ _ had (by assumption)
    have h16 := Proof.a16 (F := F) a (m.d+x) (m.h+y)
    have hq := Proof.gen (F := F) m.d hh
    simp only [go]
    split
    · simp [Good, Proof.zero, h16, h7, hq, ht]; exact hw
    · rename_i ha
      simp [Good, Proof.zero, hg.resolve_right ha, h16, h7, hq, ht]; exact hw

theorem hit_sound {m : Mem} (hm : Good F m) {p : List Cmd} {dd : Bool}
    (hit : Hit F dd p m) : Proof F 1 := by
  induction p generalizing m with
  | nil => exact False.elim hit
  | cons c p ih =>
    obtain ⟨hm',hs⟩ := sound F hm c dd
    exact Or.elim hit hs (ih hm')

theorem seq {p q : List Cmd} {m r n : Mem}
    (hp : Exec F p m r) (hq : Exec F q r n) : Exec F (p++q) m n := by
  induction p generalizing m with
  | nil => change m = r at hp; subst m; exact hq
  | cons c p ih => exact ⟨hp.1,ih hp.2⟩

theorem hit_lift {p q : List Cmd} {dd : Bool} {m r : Mem}
    (hp : Exec F p m r) (hit : Hit F dd q r) : Hit F dd (p++q) m := by
  induction p generalizing m with
  | nil => change m = r at hp; subst m; exact hit
  | cons c p ih => exact Or.inr (ih hp.2)

def V := ax 0 1 1 none
def save (m : Mem) :=
  [F.g 0 (m.d+1) (m.h+1), F.a16 0 (m.d+1) (m.h+1),
   F.a7 0 (m.d+1) (m.h+1) m.d, Q m.d m.h]

theorem reset (m : Mem) :
    Exec F [V] m ⟨0,0,0,save F m ++ m.t :: m.w⟩ := by
  exact ⟨(fun h => nomatch h),rfl⟩

def pull := [V,sh,sh,sh,sh,sh,sh]
def setD (x : Nat) := [V,sh,sh,sh,sh,mp x]
def useQ := [V,sh,sh,sh,sh,sh]

theorem consV {p : List Cmd} {m n : Mem}
    (he : Exec F p ⟨0,0,0,save F m ++ m.t :: m.w⟩ n) : Exec F (V::p) m n :=
  ⟨(fun h => nomatch h), he⟩

theorem pop (t h d z : Nat) (w : List Nat) :
    Exec F pull ⟨t,h,d,z::w⟩ ⟨t,z,0,w⟩ := by
  unfold pull
  apply consV F
  simp [Exec,Fits,save,go,top]

theorem set (m : Mem) (x : Nat) :
    Exec F (setD x) m ⟨0,m.t,x,m.w⟩ := by
  unfold setD
  apply consV F
  simp [Exec,Fits,save,go,top,diff]

theorem gen (m : Mem) (x : Nat) :
    Exec F (setD x ++ useQ) m ⟨Q x m.t,0,0,m.w⟩ := by
  apply seq F (set F m x)
  unfold useQ
  apply consV F
  simp [Exec,Fits,save,go,top]

def many : Nat → List Cmd
 | 0 => []
 | n+1 => pull ++ many n

theorem drain (l : List Nat) (t h d z : Nat) (w : List Nat) :
    Exec F (many (l.length+1)) ⟨t,h,d,l++z::w⟩ ⟨t,z,0,w⟩ := by
  induction l generalizing h d with
  | nil => exact pop F t h d z w
  | cons a l ih =>
    exact seq F (pop F t h d a (l++z::w)) (ih a 0)


def start (w : List Nat) : Mem := ⟨0,0,0,w⟩

/-- A fixed word and a fixed prefix of the stack independently of the bottom. -/
def Makes (v : Nat) : Prop :=
  ∃ (p : List Cmd) (h d : Nat) (l : List Nat),
    ∀ w, Exec F p (start w) ⟨v,h,d,l++w⟩

def Produces (l : List Nat) : Prop :=
  ∃ (p : List Cmd) (t d : Nat),
    ∀ w, Exec F p (start w) ⟨t,top l,d,l.tail++w⟩

theorem pick {l : List Nat} {v q : Nat} {r : List Nat}
    (mem : v ∈ l) (pr : Produces F (l ++ q :: r)) : Makes F v := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    obtain ⟨p,t,d,hp⟩ := pr
    have h : ∃ z b, l ++ q :: r = z :: b := by
      cases l with
      | nil => exact ⟨q,r,rfl⟩
      | cons k s => exact ⟨k,s++q::r,rfl⟩
    obtain ⟨z,b,he⟩ := h
    change ∀ w, Exec F p (start w) ⟨t,a,d,(l++q::r)++w⟩ at hp
    rw [he] at hp
    have hnext : ∀ w, Exec F (p ++ [sh]) (start w) ⟨a,z,d,b++w⟩ := by
      intro w
      exact seq F (hp w) ⟨trivial,rfl⟩
    rcases List.mem_cons.mp mem with rfl|hv
    · exact ⟨p++[sh],z,d,b,hnext⟩
    · apply ih hv
      rw [he]
      exact ⟨p++[sh],a,d,hnext⟩

theorem seed (u : Nat) (w : List Nat) :
    Exec F (setD u) (start w) ⟨0,0,u,w⟩ := set F _ _

theorem axiom_pick {a d h u v : Nat} (hu : u ≤ d)
    (hv : v ∈ [F.a16 a d h, F.a7 a d h u] ∨
      (a ≠ d ∧ a ≠ h ∧ v = F.g a d h)) : Makes F v := by
  have hx : u + (d-u) = d := Nat.add_sub_of_le hu
  by_cases ha : a = d
  · apply pick F (q := Q u 0) (r := [0])
      (l := [F.a16 a d h, F.a7 a d h u])
    · exact hv.resolve_right fun e => e.1 ha
    refine ⟨setD u ++ [ax a (d-u) h (some 0)],0,0,?_⟩
    intro w
    apply seq F (seed F u w)
    simp [Exec,Fits,go,top,hx,ha]
  · apply pick F (q := Q u 0) (r := [0])
      (l := [0,if a=h then 0 else F.g a d h,F.a16 a d h,F.a7 a d h u])
    · rcases hv with v1|⟨_,hu0,rfl⟩
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ v1)
      · simp [hu0]
    refine ⟨setD u ++ [ax a (d-u) h none],0,0,?_⟩
    intro w
    apply seq F (seed F u w)
    simp [Exec,Fits,go,top,hx,ha]

theorem joinMP {t q : Nat} (maj : Makes F (I t q)) (minr : Makes F t) :
    Makes F q := by
  obtain ⟨p,h,d,l,hp⟩ := maj
  obtain ⟨r,h',d',k,hr⟩ := minr
  refine ⟨p ++ ([V] ++ (r ++ (many (k.length+5) ++ [mp q,sh]))),0,q,l,?_⟩
  intro w
  let m : Mem := ⟨I t q,h,d,l++w⟩
  apply seq F (hp w)
  apply seq F (reset F m)
  apply seq F (hr _)
  have drain' := drain F (k++save F m) t h' d' (I t q) (l++w)
  rw [List.append_assoc, List.length_append] at drain'
  apply seq F drain'
  simp [Exec,Fits,go,top]

theorem complete {v : Nat} (cert : Proof F v) : Makes F v := by
  induction cert with
  | zero => exact ⟨[],0,0,[],fun _ => rfl⟩
  | a16 a d h => exact axiom_pick F (a := a) (d := d) (h := h) (u := 0) (Nat.zero_le d) (.inl (by simp))
  | a7 a d h u hu => exact axiom_pick F (a := a) (h := h) hu (.inl (by simp))
  | g a d h ad ah => exact axiom_pick F (a := a) (h := h) (u := 0) (Nat.zero_le d) (.inr ⟨ad,ah,rfl⟩)
  | mp _ _ hm hn => exact joinMP F hm hn
  | gen i _ ih =>
    obtain ⟨p,h,d,l,hp⟩ := ih
    exact ⟨p ++ (setD i ++ useQ),0,0,l,fun w => seq F (hp w) (gen F _ i)⟩

theorem force (dd : Bool) (cert : Proof F 1) :
    ∃ p : List Cmd, ∀ m : Mem, ∃ n, Exec F (V::p) m n ∧ Hit F dd (V::p) m := by
  obtain ⟨p,h,d,l,hp⟩ := complete F cert
  refine ⟨p ++ (setD 0 ++ [sh]),?_⟩
  intro m
  have hr := reset F m
  have h1 := hp (save F m ++ m.t :: m.w)
  have h2 := set F ⟨1,h,d,l ++ (save F m ++ m.t :: m.w)⟩ 0
  refine ⟨_,seq F hr (seq F h1 (seq F h2 ⟨trivial,rfl⟩)),?_⟩
  exact hit_lift F hr (hit_lift F h1 (hit_lift F h2 (Or.inl rfl)))

theorem equivalence (dd : Bool) :
    Proof F 1 ↔ ∃ p : List Cmd, ∀ m : Mem, ∃ n, Exec F (V::p) m n ∧ Hit F dd (V::p) m := by
  refine ⟨force F dd, ?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨_,_,hit⟩ := hp (start [])
  exact hit_sound F ⟨.zero,.zero,by simp [start]⟩ hit

#print axioms ChimeCmd.reset
#print axioms ChimeCmd.pop
#print axioms ChimeCmd.set
#print axioms ChimeCmd.axiom_pick
#print axioms ChimeCmd.equivalence
end ChimeCmd
