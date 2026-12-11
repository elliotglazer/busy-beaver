import NPARec
noncomputable section
namespace NightPA.Back
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "cI" => cIA A
local notation "cQ" => cQA A
local notation "cE" => cEA A
local notation "cM" => cMA A
local notation "cF" => cFA A
local notation "cAnd" => cAndA
local notation "cMt" => cMtA
local notation "O" => CProofA A
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

omit [PAModel M] in
theorem jI : J168.cIA A = cIA A := rfl
omit [PAModel M] in
theorem jQ : J168.cQA A = cQA A := rfl
omit [PAModel M] in
theorem jM : J168.cMA A = cMA A := rfl
omit [PAModel M] in
theorem jE : J168.cEA A = cEA A := rfl

abbrev Arr (p q : A) := O (cI p q)
abbrev Both (p q : A) := Arr p q ∧ Arr q p

variable {a b c d e u x y p q : PAM M}

theorem pre (e : A) (h : Arr a b) : Arr (cI b e) (cI a e) :=
  cProof_mp (cProof_cB a b e) h

theorem post (e : A) (h : Arr a b) : Arr (cI e a) (cI e b) :=
  cProof_mp (cProof_cB' e a b) h

theorem mapI (h : Arr a b) (k : Arr c d) : Arr (cI b c) (cI a d) :=
  cProof_cComp (pre c h) (post a k)

theorem refl (x : A) : Both x x := ⟨cProof_cId x,cProof_cId x⟩

theorem bothI (h : Both a b) (k : Both c d) : Both (cI a c) (cI b d) :=
  ⟨mapI h.2 k.1,mapI h.1 k.2⟩

theorem bothQ (x : A) (h : Both a b) : Both (cQ x a) (cQ x b) :=
  ⟨cProof_cRM x _ _ h.1,cProof_cRM x _ _ h.2⟩

theorem chain (h : Both a b) (k : Both b c) : Both a c :=
  ⟨cProof_cComp h.1 k.1,cProof_cComp k.2 h.2⟩

theorem useThm (b : A) (h : O a) : Arr (cI a b) b :=
  cProof_mp (cProof_mp (cProof_cSwap (cI a b) a b) (cProof_cId (cI a b))) h

theorem fork (h : Arr x (cI a b)) (k : Arr x a) : Arr x b :=
  cProof_mp (cProof_mp (cProof_cS x a b) h) k

theorem pairFork (h : Arr x a) (k : Arr x b) : Arr x (cAnd a b) :=
  fork (cProof_cComp h (cProof_cAnd_intro2 a b)) k

theorem boxedAnd (w a b : A) :
    Arr (cQ w a) (cI (cQ w b) (cQ w (cAnd a b))) := by
  have pair := cProof_cRM w _ _ (cProof_cAnd_intro2 a b)
  have elim : Arr (cQ w (cI b (cAnd a b))) (cI (cQ w b) (cQ w (cAnd a b))) :=
    cProof_mp (cProof_cSwap _ _ _) (cProof_cAxA1 b w (cAnd a b))
  exact cProof_cComp pair elim

theorem contra (a b : A) : Both (cI a b) (cI (neg b) (neg a)) :=
  ⟨cProof_cContra a b,cProof_cContraN b a⟩

theorem disj (a b : A) : Arr (cI (cI a b) b) (cI (neg a) b) :=
  pre b (post a (cProof_cExFalso b))

theorem orFlip (m a : A) : Both (cI (cI m a) a) (cI (neg a) m) := by
  refine ⟨?_,?_⟩
  · exact cProof_cComp (disj m a)
      (cProof_cComp (cProof_cContra (neg m) a) (post (neg a) (cProof_cDne m)))
  · exact cProof_cComp (cProof_cB (neg a) m a)
      (post (cI m a) (cProof_cPeirce a cF))

theorem unrestricted (a d h u : A) : O (cAxA7A A a d h u) :=
  cProof_cComp (cProof_cB (cI a u) d a)
    (post (cI d a) (cProof_cComp (cProof_cPeirce a u) (cProof_cK a h)))

theorem diagFalse (p : A) : Arr (diag p) cF := by
  let m := cM 1 p
  have hp : cPureMemA (neg (cI m m)) = 1 := by
    simp only [neg,m,cPureMemA_cIA,cPureMemA_cMA,cPureMemA_cFA,and_self]
  exact cProof_cComp (cProof_cT 3 _ hp) (useThm cF (cProof_cId m))

theorem lift16 (a d h bot : A) (b0 : Arr bot cF) :
    O (cI (cQ d (cI (cI (cQ d h) a) a)) (cI (cI (cQ d a) bot) h)) :=
  cProof_cComp (cProof_cRM d _ _ (disj (cQ d h) a))
    (cProof_cComp (cProof_axA16 h a d) (pre h (post (cQ d a) b0)))

theorem transA16 (a d h : A) : O (t (J168.cAxA16A A a d h)) := by
  simp only [J168.cAxA16A,jI,jQ,jM,tI,tQ,tD]
  exact lift16 (t a) (f d) (t h) (diag (f d)) (diagFalse (f d))

theorem transA7 (a d h u : A) : O (t (J168.cAxA7A A a d h u)) := by
  simp only [J168.cAxA7A,jI,tI]
  exact unrestricted (t a) (t d) (t h) (t u)

#print axioms transA16
#print axioms transA7
end NightPA.Back
