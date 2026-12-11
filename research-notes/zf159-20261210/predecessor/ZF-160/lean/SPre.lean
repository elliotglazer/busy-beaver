import SSerial
namespace ChimeCmd.Spruce.Clock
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

theorem dec_B {k x : Nat} (m : Mem) (h : k+1 ≤ B x) : (decode k m).2 ≤ x := by
  have hg := growth k m
  apply Nat.le_of_not_gt; intro hn
  have he := bstrict hn
  unfold B at *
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
    B (B (B y)) - (j+2) = v+1 ∧
    decode v m = (if j=m.h+j then (ax j (j+1) j (some (U (y-j+C 0 j)).1), (U (y-j+C 0 j)).2)
       else (ax j (j+1) j none,y-j)) := by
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
  · have he : j ≠ m.d+(j+1) := by omega
    simp only [decode,unpair_pair,Nat.add_sub_cancel]
    by_cases hm : m.h=0
    · simp [he,hm]
    · simp [he,hm]

theorem short {j v : Nat} (h : j ≤ B v) :
    (U (B v-j+C 0 j)).2 ≤ B j := by
  have e : B v-j+C 0 j = B v + tri j := by
    change B v-j+(tri (0+j)+j) = _
    rw [Nat.zero_add]
    omega
  rw [e]
  have h' := walk_le (B v) (tri j)
  rw [show B v = C (v+1) 0 by rw [btri];simp [C,tri], unpair_pair] at h'
  rw [show B v = C (v+1) 0 by rw [btri];simp [C,tri], btri,tri_step]
  simp only at h'
  omega

theorem twice_tri (k v : Nat) (hv : 2*k ≤ v) : k*(v+1) ≤ B v := by
  rw [btri,tri,Nat.le_div_iff_mul_le (by decide : 0<2)]
  rw [Nat.mul_comm k, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end ChimeCmd.Spruce.Clock
