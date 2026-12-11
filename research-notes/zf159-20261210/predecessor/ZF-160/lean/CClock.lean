import CSerial
namespace ChimeCmd.Clock
open Cmd

variable {F : Schemes} {dd : Bool}
/-- An exhausted, nonhalting payload, along with its total charge. -/
inductive Done (F : Schemes) (dd : Bool)  : Nat → Mem → Nat → Prop where
 | nil (m) : Done F dd 0 m 0
 | step (k m v) (safe : ¬ Trip dd (decode k m).1 m)
     (rest : Done F dd (decode k m).2 (go F (decode k m).1 m) v) :
     Done F dd (k+1) m (1 + v)

def Force (F : Schemes) (dd : Bool) (t : Nat) :=
  ∀ m z, ¬ Done F dd t m z

theorem done_cons {k z : Nat} {m : Mem} {p : Cmd × Nat}
    (h : Done F dd (k+1) m z) (hp : decode k m = p) :
    ¬ Trip dd p.1 m ∧ ∃ v, z = 1 + v ∧ Done F dd p.2 (go F p.1 m) v := by
  cases h with
  | step k m v safe rest => subst p; exact ⟨safe,v,rfl,rest⟩

theorem coded_hit {p : List Cmd} {m n : Mem} (he : Exec F p m n)
    (hh : Hit F dd p m) (z : Nat) : ¬ Done F dd (encode p) m z := by
  intro hd
  induction p generalizing m z with
  | nil => exact hh
  | cons c p ih =>
    obtain ⟨s,v,_,rest⟩ := done_cons hd (dec_pack c m (encode p) he.1)
    exact ih he.2 (hh.resolve_left s) v rest

theorem coded_force (pf : Proof F 1) (dd : Bool) :
    ∃ t, Force F dd t := by
  obtain ⟨p,h⟩ := force F dd pf
  refine ⟨encode (V::p),fun m z => ?_⟩
  obtain ⟨n,he,hh⟩ := h m
  exact coded_hit he hh z

def B (x : Nat) := C 0 x + 1
def pad : Nat → Nat → Nat
 | 0,x => x
 | k+1,x => B (pad k x)

theorem btri (x : Nat) : B x = tri (x+1) := by
  rw [tri_step]; simp [B,C,tri]
theorem blt (x : Nat) : x < B x := Nat.lt_succ_of_le (pair_bounds 0 x).2
theorem bstrict {x y : Nat} (h : x < y) : B x < B y := by
  rw [btri,btri,tri_step y]
  have : tri (x+1) ≤ tri y := tri_mono h
  omega
theorem pad_lb (k x : Nat) : x+k ≤ pad k x := by
  induction k with
  | zero => simp [pad]
  | succ k ih => rw [pad]; have := blt (pad k x); omega

theorem force_B {t : Nat} (h : Force F dd t) : Force F dd (B t) := by
  intro m z hd
  have he : decode (C 0 t) m = (sh,t) := by simp [decode]
  obtain ⟨_,v,_,rest⟩ := done_cons hd he
  exact h _ v rest

theorem force_pad {t : Nat} (h : Force F dd t) (k : Nat) :
    Force F dd (pad k t) := by
  induction k with
  | zero => exact h
  | succ k ih => exact force_B ih

theorem fst_bound (k : Nat) (m : Mem) : (decode k m).2 ≤ (U k).2 := by
  have h2 := snd_le (U k).2
  have h3 := snd_le (U (U k).2).2
  have h4 := snd_le (U (U (U k).2).2).2
  simp only [decode]
  split
  · exact Nat.le_refl _
  split
  · exact h2
  split
  · exact Nat.le_trans h4 (Nat.le_trans h3 h2)
  · exact Nat.le_trans h3 h2

theorem dec_B {k x : Nat} (m : Mem) (h : k+1 ≤ B x) : (decode k m).2 ≤ x := by
  apply Nat.le_trans (fst_bound k m)
  have htri := tri_mono (Nat.le_add_left (U k).2 (U k).1)
  have hc := pair_unpair k
  change tri ((U k).1+(U k).2) + (U k).2 = k at hc
  apply Nat.le_of_not_gt; intro hn
  have hu := bstrict hn
  rw [btri (U k).2,tri_step] at hu
  omega

def Cheap (F : Schemes) (dd : Bool) (x u : Nat) :=
  ∀ {p m z}, p ≤ x → Done F dd p m z → z ≤ u

theorem cheap0 : Cheap F dd 0 0 := by
  rintro p m z hp hd
  have : p=0 := by omega
  subst p; cases hd; simp

theorem cheap_step {x u y : Nat} (h : Cheap F dd x u)
    (hxy : y ≤ B x) : Cheap F dd y (u+1) := by
  intro p m z hy hd
  cases hd with
  | nil => exact Nat.zero_le _
  | step k m v safe rest =>
    have hz := h (dec_B m (Nat.le_trans hy hxy)) rest
    omega

theorem cheap_self (x : Nat) : Cheap F dd x x := by
  induction x with
  | zero => exact cheap0
  | succ x ih => exact cheap_step ih (blt x)

theorem cheap_pad {x u : Nat} (h : Cheap F dd x u) (k : Nat) :
    Cheap F dd (pad k x) (u+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact cheap_step ih (Nat.le_refl _)

theorem diagonal {j y : Nat} (h : j ≤ y) : C 0 y = C j (y-j) + j := by
  change tri (0+y)+y = tri (j+(y-j))+(y-j)+j
  rw [Nat.zero_add, show j+(y-j)=y by omega]
  omega

theorem near_mp (y : Nat) (m : Mem) :
    B (B y) - 1 = C 1 (C 0 y) + 1 ∧ decode (C 1 (C 0 y)) m = (mp 0,y) := by
  constructor
  · have h := diagonal (j:=1) (y:=B y) (by have := blt y; omega)
    unfold B at *
    simpa using h
  · simp [decode]

theorem near_ax {j y : Nat} (m : Mem) (h : j+2 ≤ y) :
    let v := C (j+2) (C (j+1) (C j (y-j)))
    B (B (B y)) - (j+2) = v+1 ∧ decode v m = (ax j (j+1) j none, y-j) := by
  have e0 := diagonal (j:=j) (y:=y) (by omega)
  have e1 := diagonal (j:=j+1) (y:=B y) (by have := blt y; omega)
  have e2 := diagonal (j:=j+2) (y:=B (B y)) (by have := blt y; have := blt (B y); omega)
  have h1 : B y - (j+1) = C j (y-j) := by unfold B;omega
  rw [h1] at e1
  have h2 : B (B y) - (j+2) = C (j+1) (C j (y-j)) := by
    rw [show B (B y) = C 0 (B y) + 1 from rfl]; omega
  rw [h2] at e2
  constructor
  · change C 0 (B (B y)) + 1 - (j+2) = _; omega
  · have hn : j ≠ m.d + (j+1) := by omega
    simp [decode,hn]

def mantle : Nat → Nat → Nat
 | 0,x => x
 | m+1,x => B (B (B (mantle m x)))

theorem mantle_lb (m x : Nat) : x ≤ mantle m x := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [mantle]
    have h := blt (mantle m x)
    have h' := blt (B (mantle m x))
    have h'' := blt (B (B (mantle m x)))
    omega

theorem mantle_force {x : Nat} (hx : Force F dd x) (m : Nat) :
    Force F dd (mantle m x) := by
  induction m with
  | zero => exact hx
  | succ m ih => exact force_B (force_B (force_B ih))

theorem mantle_cheap {x u : Nat} (hx : Cheap F dd x u) (m : Nat) :
    Cheap F dd (mantle m x) (u+3*m) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [show u+3*(m+1)=u+3*m+1+1+1 by omega]
    exact cheap_step (cheap_step (cheap_step ih (Nat.le_refl _)) (Nat.le_refl _))
      (Nat.le_refl _)

theorem fringe {x u : Nat} (hf : Force F dd x) (hc : Cheap F dd x u)
    {m j z : Nat} {r : Mem} (hj : j ≤ x)
    (hd : Done F dd (mantle m x - j) r z) :
    2*m < j ∧ z ≤ m + u := by
  induction m generalizing j z r with
  | zero =>
    by_cases hz : j=0
    · subst j
      exact False.elim (hf r z hd)
    have hh := hc (Nat.sub_le x j) hd
    exact ⟨by omega,by simpa using hh⟩
  | succ m ih =>
    rw [mantle] at hd
    have hf' := mantle_force hf m
    have hmx := mantle_lb m x
    cases j with
    | zero => exact False.elim ((force_B (force_B (force_B hf'))) r z hd)
    | succ j =>
      cases j with
      | zero =>
        obtain ⟨e,dm⟩ := near_mp (B (mantle m x)) r
        rw [e] at hd
        obtain ⟨_,v,_,h⟩ := done_cons hd dm
        exact False.elim (force_B hf' _ v h)
      | succ j =>
        obtain ⟨e,da⟩ := near_ax (j:=j) (y:=mantle m x) r (by omega)
        rw [e] at hd
        obtain ⟨_,v,hz,h⟩ := done_cons hd da
        have h' := ih (j:=j) (by omega) h
        obtain ⟨_,_⟩ := h'
        constructor <;> omega

theorem twice_tri (k v : Nat) (hv : 2*k ≤ v) : k*(v+1) ≤ B v := by
  rw [btri,tri,Nat.le_div_iff_mul_le (by decide : 0<2)]
  rw [Nat.mul_comm k, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A barrier which no full failed-script execution starting below can cross. -/
theorem barrier (n : Nat) (pf : Proof F 1) (dd : Bool) :
    ∃ p, n ≤ p ∧ ∀ {l m z}, l ≤ p → Done F dd l m z → l+z ≤ p := by
  obtain ⟨t,hf⟩ := coded_force pf dd
  let k := 10+n
  let x := pad (k+1) t
  let u := t+(k+1)
  have hx : Force F dd x := force_pad hf _
  have hc : Cheap F dd x u := cheap_pad (cheap_self t) _
  have lo := pad_lb k t
  have huge : 5*u ≤ x :=
    Nat.le_trans (Nat.mul_le_mul_left 5 (show u ≤ pad k t+1 by unfold u;omega))
      (twice_tri 5 _ (by unfold k at *;omega))
  have hnx : n ≤ x := by unfold u k at huge;omega
  let p := mantle u x
  refine ⟨p,Nat.le_trans hnx (mantle_lb _ _),?_⟩
  intro l m z hl hd
  by_cases h : p-l ≤ x
  · have he : mantle u x - (p-l) = l := by change p-(p-l)=l;omega
    rw [← he] at hd
    obtain ⟨ht,hh⟩ := fringe hx hc h hd
    omega
  · have hh := mantle_cheap hc u hl hd
    omega

#print axioms barrier
end ChimeCmd.Clock
