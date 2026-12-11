/- A separate label map on all natural codes of the original CGB2Calc. -/
import CAudit
import Cryptids.Zf173.CGB2Calc
namespace ChimeTags
open ConjectureMachines.Zf173.CGB2Calc Chime ChimeAudit
variable {W : Type} {f : Frame W}
set_option maxHeartbeats 1000000

def p := t 0
def q := t 1
def n0 := t 2
def s := t 3

theorem tInj {a b : Nat} (eq : t a = t b) : a = b := by
  unfold t ChimeCmd.I at eq
  have e := ChimeCmd.pair_inj (a:=ChimeCmd.Q a 0) (b:=ChimeCmd.Q a 0)
    (c:=ChimeCmd.Q b 0) (d:=ChimeCmd.Q b 0) (by omega)
  have k : ChimeCmd.Q a 0 = ChimeCmd.Q b 0 := (congrArg Prod.fst e)
  unfold ChimeCmd.Q at k
  have h := ChimeCmd.pair_inj (a:=a) (b:=0) (c:=b) (d:=0) (by omega)
  exact (congrArg Prod.fst h)

theorem tDiff {a b : Nat} (h : a ≠ b) : t a ≠ t b := fun e => h (tInj e)

theorem ss (l : Raw f) : Safe (laws l) p q s :=
  ⟨tt l 3,tDiff (by decide),tDiff (by decide)⟩

theorem names (l : Raw f) : Names (laws l) p q n0 :=
  ⟨tt l 0,tt l 1,tt l 2,tDiff (by decide),tDiff (by decide),tDiff (by decide)⟩

theorem start (l : Raw f) (w : W) : ∃ v, Mark f p q n0 v := by
  obtain ⟨_,_,_,_,v,_,_,_,_,h⟩ := seeds (laws l) (names l) w
  exact ⟨v,h⟩

def top : Pure := .imp .bot .bot
def tester (x y : Nat) : Pure := .box s
  ((Pure.imp (.mem x s) (.mem y s)).con (Pure.imp (.mem s x) (.mem s y)))

theorem ux (n : Nat) (hn : ¬n < 4) : cFst ((n-4)/4) < n := by
  have := cFst_le ((n-4)/4); omega

theorem uy (n : Nat) (hn : ¬n < 4) : cSnd ((n-4)/4) < n := by
  have := cSnd_le ((n-4)/4); omega

def lab (i : Nat) (_a : Pure) := t (i+4)
def tr (n : Nat) : Pure :=
  if hn : n < 4 then
    if n=0 ∨ n=3 then top else .bot
  else
    let y := cFst ((n-4)/4)
    let x := cSnd ((n-4)/4)
    let b := tr y
    let a := tr x
    if (n-4)%4 = 0 then .imp a b
    else if (n-4)%4 = 1 then .box (lab y b) a
    else if (n-4)%4 = 2 then
      if x=y then top else (Pure.mem (lab y b) (lab x a)).notF
    else (tester (lab x a) (lab y b)).notF
termination_by n
decreasing_by
  · exact ux n hn
  · exact uy n hn

def idx (n : Nat) := lab n (tr n)

theorem idx_inj {m n : Nat} (h : idx m = idx n) : m = n := Nat.add_right_cancel (tInj (a:=m+4) (b:=n+4) h)

theorem diff {m n : Nat} (h : m ≠ n) : idx m ≠ idx n := fun e => h (idx_inj e)

theorem it (m : Nat) : idx m ≠ s := tDiff (a:=m+4) (b:=3) (by omega)
theorem safe (l : Raw f) (m : Nat) : Safe (laws l) p q (idx m) :=
  ⟨tt l (m+4),tDiff (a:=m+4) (b:=0) (by omega),tDiff (a:=m+4) (b:=1) (by omega)⟩

theorem g0 : tr 0 = top := by rw [tr]; rfl
theorem g1 : tr 1 = .bot := by rw [tr]; rfl
theorem g2 : tr cF = .bot := by rw [tr]; rfl
theorem g3 : tr 3 = top := by rw [tr]; rfl

theorem gi (a b : Nat) : tr (cI a b) = .imp (tr a) (tr b) := by
  have h : 4 ≤ cI a b ∧ (cI a b - 4) / 4 = cPair b a ∧ (cI a b - 4) % 4 = 0 := by
    unfold cI; refine ⟨?_,?_,?_⟩ <;> omega
  rw [tr]; simp [Nat.not_lt.mpr h.1,h.2.1,h.2.2]

theorem gq (i a : Nat) : tr (cQ i a) = .box (idx i) (tr a) := by
  have h : 4 ≤ cQ i a ∧ (cQ i a - 4) / 4 = cPair i a ∧ (cQ i a - 4) % 4 = 1 := by
    unfold cQ; refine ⟨?_,?_,?_⟩ <;> omega
  rw [tr]; simp [Nat.not_lt.mpr h.1,h.2.1,h.2.2,idx]

theorem gm (a b : Nat) : tr (cM a b) =
    if a=b then top else (Pure.mem (idx b) (idx a)).notF := by
  have h : 4 ≤ cM a b ∧ (cM a b - 4) / 4 = cPair b a ∧ (cM a b - 4) % 4 = 2 := by
    unfold cM; refine ⟨?_,?_,?_⟩ <;> omega
  rw [tr]; simp [Nat.not_lt.mpr h.1,h.2.1,h.2.2,idx]

theorem ge (a b : Nat) : tr (cE a b) = (tester (idx a) (idx b)).notF := by
  have h : 4 ≤ cE a b ∧ (cE a b - 4) / 4 = cPair b a ∧ (cE a b - 4) % 4 = 3 := by
    unfold cE; refine ⟨?_,?_,?_⟩ <;> omega
  rw [tr]; simp [Nat.not_lt.mpr h.1,h.2.1,h.2.2,idx]

theorem tests (l : Raw f) (x y : Nat) : (tester (idx x) (idx y)).ok ∧
    (tester (idx x) (idx y)).safe (laws l) p q := by
  simp [tester,Pure.con,Pure.notF,Pure.ok,Pure.safe,it,Ne.symm (it x),Ne.symm (it y),ss l]

theorem absent {x y n : Nat} (xn : n ≠ x) (yn : n ≠ y) :
    (tester (idx x) (idx y)).fresh (idx n) := by
  simp [tester,Pure.con,Pure.notF,Pure.fresh,Ne.symm (it n),diff (Ne.symm xn),diff (Ne.symm yn)]

theorem facts (l : Raw f) (n : Nat) : (tr n).ok ∧ (tr n).safe (laws l) p q ∧
    ∀ k, n ≤ k → (tr n).fresh (idx k) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 4
    · rw [tr, dite_eq_left hn]
      split <;> simp [top,Pure.ok,Pure.safe,Pure.fresh]
    let x := cSnd ((n-4)/4)
    let y := cFst ((n-4)/4)
    have xn : x < n := uy n hn
    have yn : y < n := ux n hn
    obtain ⟨xo,xs,xf⟩ := ih x xn
    obtain ⟨yo,ys,yf⟩ := ih y yn
    have fx : ∀ k, n ≤ k → idx x ≠ idx k := fun k h => diff (by omega)
    have fy : ∀ k, n ≤ k → idx y ≠ idx k := fun k h => diff (by omega)
    rw [tr,dite_eq_right hn]
    dsimp only
    split
    · exact ⟨⟨xo,yo⟩,⟨xs,ys⟩,fun k h => ⟨xf k (by omega),yf k (by omega)⟩⟩
    split
    · exact ⟨xo,⟨safe l y,xs⟩,fun k h => ⟨fy k h,xf k (by omega)⟩⟩
    split
    · split
      · simp [top,Pure.ok,Pure.safe,Pure.fresh]
      next h =>
        have xy : x ≠ y := h
        exact ⟨⟨diff (Ne.symm xy),True.intro⟩,⟨True.intro,True.intro⟩,
          fun k hk => ⟨⟨fy k hk,fx k hk⟩,True.intro⟩⟩
    · exact ⟨⟨(tests l x y).1,True.intro⟩,⟨(tests l x y).2,True.intro⟩,
        fun k hk => ⟨absent (x:=x) (y:=y) (n:=k) (by omega) (by omega),True.intro⟩⟩

theorem free (m : Nat) : idx m ≠ n0 := tDiff (a:=m+4) (b:=2) (by omega)

theorem go (l : Raw f) (m : Nat) {w v : W} (r : f.r (idx m) w v) (mw : Mark f p q n0 w) :
    Mark f p q n0 v :=
  ⟨safeMove (laws l) (safe l m) r mw.1,fun k =>
    mw.2 ((vm (laws l) (safe l m).1 (safe l m).2.1 (free m) r).mpr k)⟩

#print axioms start
#print axioms idx_inj
#print axioms facts
#print axioms go
end ChimeTags
